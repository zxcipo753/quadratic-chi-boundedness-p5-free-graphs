module

public import PFive.Numbers

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive

variable {V : Type} {G : SimpleGraph V} {s A B D X : Finset V} {a b : V}

def Conn (G : SimpleGraph V) (s : Finset V) :=
  ∀ A ⊆ s, A.Nonempty → (∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A) → s ⊆ A

def Bi (G : SimpleGraph V) (s : Finset V) := Conn G s ∧ Conn Gᶜ s

structure Stop (G : SimpleGraph V) (s A : Finset V) : Prop where
  sub : A ⊆ s
  ne : A.Nonempty
  md : ModuleOn G s A
  bi : Bi G A

def MaxChild (G : SimpleGraph V) (s A : Finset V) :=
  A ⊂ s ∧ A.Nonempty ∧ ModuleOn G s A ∧
  ∀ B, B ⊂ s → ModuleOn G s B → A ⊆ B → B ⊆ A

def Comp (G : SimpleGraph V) (s A : Finset V) :=
  A ⊆ s ∧ A.Nonempty ∧ Conn G A ∧ ∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A

def Child (G : SimpleGraph V) (s A : Finset V) :=
  if ¬ Conn G s then Comp G s A else
  if ¬ Conn Gᶜ s then Comp Gᶜ s A else MaxChild G s A

def Partition (s : Finset V) (F : Finset V → Prop) :=
  (∀ A, F A → A ⊆ s ∧ A.Nonempty) ∧
  (∀ a ∈ s, ∃ A, F A ∧ a ∈ A) ∧
  ∀ A, F A → ∀ B, F B → ∀ a ∈ A, a ∈ B → A = B

theorem ModuleOn.sub (h : ModuleOn G s A) (bs : B ⊆ s) : ModuleOn G B A :=
  fun z hz => h z (bs hz)

theorem ModuleOn.trans (h : ModuleOn G s A) (k : ModuleOn G A B) (ba : B ⊆ A) :
    ModuleOn G s B := by
  intro z hz nz x hx y hy zx
  by_cases za : z ∈ A
  · exact k z za nz x hx y hy zx
  exact h z hz za x (ba hx) y (ba hy) zx

theorem ModuleOn.compl (h : ModuleOn G s A) : ModuleOn Gᶜ s A := by
  intro z hz nz x hx y hy e
  exact ⟨fun eq => nz (eq.symm ▸ hy),fun zy => e.2 (h z hz nz y hy x hx zy)⟩

theorem ModuleOn.union (h : ModuleOn G s A) (k : ModuleOn G s B)
    (ha : a ∈ A) (hb : a ∈ B) : ModuleOn G s (A ∪ B) := by
  intro z hz nz u hu v hv zu
  have za : z ∉ A := fun t => nz (mem_union_left _ t)
  have zb : z ∉ B := fun t => nz (mem_union_right _ t)
  have eq := (mem_union.mp hu).elim (fun t => h z hz za u t a ha zu)
    (fun t => k z hz zb u t a hb zu)
  exact (mem_union.mp hv).elim (fun t => h z hz za a ha v t eq)
    (fun t => k z hz zb a hb v t eq)

theorem module_single (G : SimpleGraph V) (s : Finset V) (a : V) : ModuleOn G s {a} := by
  simp [ModuleOn]

theorem module_self (G : SimpleGraph V) (s : Finset V) : ModuleOn G s s :=
  fun _ hz nz => (nz hz).elim

theorem conn_single (G : SimpleGraph V) (a : V) : Conn G {a} := by
  rintro A sub ⟨x,hx⟩ _
  exact singleton_subset_iff.mpr ((mem_singleton.mp (sub hx)) ▸ hx)

theorem stop_single (G : SimpleGraph V) (ha : a ∈ s) : Stop G s {a} :=
  ⟨singleton_subset_iff.mpr ha,singleton_nonempty _,module_single _ _ _,
    conn_single _ _,conn_single _ _⟩

theorem Comp.md (c : Comp G s A) : ModuleOn G s A :=
  fun z hz nz x hx _ _ e => (nz (c.2.2.2 x hx z hz e.symm)).elim

theorem component (G : SimpleGraph V) (ha : a ∈ s) : Comp G s (part G s a) := by
  refine ⟨filter_subset _ _,⟨a,root_mem ha⟩,?_,fun _ hx _ hy => part_step hx hy⟩
  intro B sub ne closed
  have eq (x) (hx : x ∈ part G s a) : x ∈ B ↔ a ∈ B := by
    refine part_induct (P := fun y => y ∈ B ↔ a ∈ B) ha Iff.rfl ?_ hx
    intro u hu ih v hv uv
    exact Iff.trans ⟨fun h => closed v h u hu uv.symm,
      fun h => closed u h v (part_step hu hv uv) uv⟩ ih
  exact fun x hx => (eq x hx).mpr ((eq _ (sub ne.choose_spec)).mp ne.choose_spec)

theorem Conn.into (h : Conn G B) (c : Comp G s A) (bs : B ⊆ s)
    (ha : a ∈ A) (hb : a ∈ B) : B ⊆ A := by
  have sub : B ⊆ B ∩ A := h _ inter_subset_left ⟨a,mem_inter.mpr ⟨hb,ha⟩⟩
    (fun x hx y hy e => mem_inter.mpr ⟨hy,c.2.2.2 x (mem_inter.mp hx).2 y (bs hy) e⟩)
  exact sub.trans inter_subset_right

theorem Comp.unique (c : Comp G s A) (d : Comp G s B) (ha : a ∈ A) (hb : a ∈ B) :
    A = B := Subset.antisymm (c.2.2.1.into d c.1 hb ha) (d.2.2.1.into c d.1 ha hb)

theorem Comp.cross (c : Comp G s A) (m : ModuleOn G s B) (bs : B ⊆ s)
    (ha : a ∈ A) (hb : a ∈ B) (out : ¬ B ⊆ A) : A ⊆ B := by
  obtain ⟨z,hz,nz⟩ := not_subset.mp out
  have sub : A ⊆ A ∩ B := by
    refine c.2.2.1 _ inter_subset_left ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩ ?_
    intro x hx y hy e
    refine mem_inter.mpr ⟨hy,?_⟩
    by_contra ny
    exact nz (c.2.2.2 y hy z (bs hz) (m y (c.1 hy) ny x (mem_inter.mp hx).2 z hz e.symm))
  exact sub.trans inter_subset_right

theorem extend_module (lt : A ⊂ s) (ne : A.Nonempty) (md : ModuleOn G s A) :
    ∃ B, MaxChild G s B ∧ A ⊆ B := by
  let F := s.powerset.filter fun B => B ⊂ s ∧ ModuleOn G s B ∧ A ⊆ B
  have mem (B) (bs : B ⊂ s) (mb : ModuleOn G s B) (ab : A ⊆ B) : B ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr bs.1,bs,mb,ab⟩
  obtain ⟨B,hb,mx⟩ := exists_max_image F Finset.card ⟨A,mem A lt md (Subset.refl _)⟩
  obtain ⟨bs,mb,ab⟩ := (mem_filter.mp hb).2
  exact ⟨B,⟨bs,ne.mono ab,mb,fun C cs mc bc =>
    (eq_of_subset_of_card_le bc (mx C (mem C cs mc (ab.trans bc)))) ▸ Subset.refl _⟩,ab⟩

/-- A crossing pair of modules imposes constant adjacency across
the cut separating the first difference from the second module. -/
theorem crossing (ma : ModuleOn G s A) (mb : ModuleOn G s B)
    (as' : A ⊆ s) (bs : B ⊆ s) (ha : a ∈ A) (_na : a ∉ B)
    (hb : b ∈ B) (nb : b ∉ A) (e : G.Adj a b) :
    ∀ x ∈ A, x ∉ B → ∀ y ∈ B, G.Adj x y := by
  intro x hx nx y hy
  exact mb x (as' hx) nx b hb y hy (ma b (bs hb) nb a ha x hx e.symm).symm

theorem no_cut (c : Conn G X) (bx : B ⊆ X) (ne : B.Nonempty)
    (nx : ¬ X ⊆ B) (cut : ∀ x ∈ X, x ∉ B → ∀ y ∈ B, ¬ G.Adj x y) : False := by
  apply nx
  refine c B bx ne ?_
  intro y hy x hx e
  by_contra n
  exact cut x hx n y hy e.symm

theorem bi_cut (c : Bi G X) (bx : B ⊆ X) (ne : B.Nonempty) (nx : ¬ X ⊆ B)
    (const : ∀ x ∈ X, x ∉ B → ∀ y ∈ B, G.Adj x y)
    : False :=
  no_cut c.2 bx ne nx fun x hx nx' y hy e => e.2 (const x hx nx' y hy)

theorem Stop.strong (h : Stop G s A) (mb : ModuleOn G s B) (bs : B ⊆ s)
    (ha : a ∈ A) (hb : a ∈ B) : A ⊆ B ∨ B ⊆ A := by
  by_contra! bad
  obtain ⟨u,hu,nu⟩ := not_subset.mp bad.1
  obtain ⟨v,hv,nv⟩ := not_subset.mp bad.2
  have ne : (A ∩ B).Nonempty := ⟨_,mem_inter.mpr ⟨ha,hb⟩⟩
  have nx : ¬ A ⊆ A ∩ B := fun t => bad.1 (t.trans inter_subset_right)
  have out (x) (hx : x ∈ A) (n : x ∉ A ∩ B) : x ∉ B :=
    fun k => n (mem_inter.mpr ⟨hx,k⟩)
  by_cases e : G.Adj u v
  · exact bi_cut h.bi inter_subset_left ne nx fun x hx n y hy =>
      crossing h.md mb h.sub bs hu nu hv nv e x hx (out x hx n) y (mem_inter.mp hy).2
  have f : Gᶜ.Adj u v := ⟨by rintro rfl; contradiction,e⟩
  exact no_cut h.bi.1 inter_subset_left ne nx fun x hx n y hy =>
    (crossing h.md.compl mb.compl h.sub bs hu nu hv nv f
      x hx (out x hx n) y (mem_inter.mp hy).2).2

theorem max_unique (c : Bi G s) (h : MaxChild G s A) (k : MaxChild G s B)
    (ha : a ∈ A) (hb : a ∈ B) : A = B := by
  by_cases ab : A ⊆ B
  · exact Subset.antisymm ab (h.2.2.2 B k.1 k.2.2.1 ab)
  have ba : ¬ B ⊆ A := fun t => ab (k.2.2.2 A h.1 h.2.2.1 t)
  have cover : s ⊆ A ∪ B := by
    by_contra n
    exact ba (subset_union_right.trans (h.2.2.2 _
      ⟨union_subset h.1.1 k.1.1,n⟩ (h.2.2.1.union k.2.2.1 ha hb) subset_union_left))
  obtain ⟨u,hu,nu⟩ := not_subset.mp ab
  obtain ⟨v,hv,nv⟩ := not_subset.mp ba
  have ax (x) (hx : x ∈ s) (n : x ∉ B) := (mem_union.mp (cover hx)).resolve_right n
  by_cases e : G.Adj u v
  · exact (bi_cut c k.1.1 k.2.1 k.1.2 fun x hx n =>
      crossing h.2.2.1 k.2.2.1 h.1.1 k.1.1 hu nu hv nv e x (ax x hx n) n).elim
  have f : Gᶜ.Adj u v := ⟨by rintro rfl; contradiction,e⟩
  exact (no_cut c.1 k.1.1 k.2.1 k.1.2 fun x hx n y hy =>
    (crossing h.2.2.1.compl k.2.2.1.compl h.1.1 k.1.1 hu nu hv nv f
      x (ax x hx n) n y hy).2).elim

theorem comp_partition (G : SimpleGraph V) (s : Finset V) : Partition s (Comp G s) :=
  ⟨fun _ h => ⟨h.1,h.2.1⟩,fun _ ha => ⟨_,component G ha,root_mem ha⟩,
    fun _ h _ k _ => h.unique k⟩

theorem prime_children (c : Bi G s) : Child G s = MaxChild G s := by
  funext A
  simp [Child,c.1,c.2]

/-- Lemma 2.2. Meeting a child and having a member outside it
expresses straddling the partition. -/
theorem tree (G : SimpleGraph V) (sz : 1 < s.card) :
    Partition s (Child G s) ∧
    (∀ A, Child G s A → A ⊂ s ∧ ModuleOn G s A) ∧
    (Bi G s → ∀ B, B ⊂ s → B.Nonempty → ModuleOn G s B → ∃ A, Child G s A ∧ B ⊆ A) ∧
    (¬ Bi G s → ∀ B ⊆ s, ModuleOn G s B → ∀ A, Child G s A →
      ∀ a ∈ A, a ∈ B → ¬ B ⊆ A → A ⊆ B) := by
  by_cases c : Conn G s
  · by_cases d : Conn Gᶜ s
    · have bi : Bi G s := ⟨c,d⟩
      rw [prime_children bi]
      refine ⟨⟨fun _ h => ⟨h.1.1,h.2.1⟩,?_,fun _ h _ k _ => max_unique bi h k⟩,
        fun _ h => ⟨h.1,h.2.2.1⟩,fun _ _ => extend_module,fun bad => (bad bi).elim⟩
      intro a ha
      have lt : ({a} : Finset V) ⊂ s := ⟨singleton_subset_iff.mpr ha,fun t =>
        sz.not_ge (by simpa using card_le_card t)⟩
      obtain ⟨A,h,sub⟩ := extend_module lt (singleton_nonempty _) (module_single G s a)
      exact ⟨A,h,sub (mem_singleton_self _)⟩
    have eq : Child G s = Comp Gᶜ s := by funext A; simp [Child,c,d]
    rw [eq]
    refine ⟨comp_partition _ _,?_,fun h => (d h.2).elim,
      fun _ _ bs md _ h _ ha hb => h.cross md.compl bs ha hb⟩
    intro A h
    exact ⟨⟨h.1,fun t => d (Subset.antisymm h.1 t ▸ h.2.2.1)⟩,by
      simpa using h.md.compl⟩
  have eq : Child G s = Comp G s := by funext A; simp [Child,c]
  rw [eq]
  exact ⟨comp_partition _ _,fun _ h => ⟨⟨h.1,fun t => c
    (Subset.antisymm h.1 t ▸ h.2.2.1)⟩,h.md⟩,fun h => (c h.1).elim,
    fun _ _ bs md _ h _ ha hb => h.cross md bs ha hb⟩

end PFive
