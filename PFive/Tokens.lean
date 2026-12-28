module

public import PFive.Cuts

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s A B D X : Finset V}
  {b : V → ℕ} {L : V → Finset J}

def Link (G : SimpleGraph V) (A B : Finset V) :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

theorem Link.symm (h : Link G A B) : Link G B A := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨v,hv,u,hu,e.symm⟩

theorem Link.join (h : Link G A B) (ma : ModuleOn G s A) (mb : ModuleOn G s B)
    (as' : A ⊆ s) (bs : B ⊆ s) (dis : Disjoint A B) :
    ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := by
  obtain ⟨x,hx,y,hy,xy⟩ := h
  intro u hu v hv
  exact mb u (as' hu) (disjoint_left.mp dis hu) y hy v hv
    (ma y (bs hy) (disjoint_left.mp dis.symm hy) x hx u hu xy.symm).symm

theorem shared (reg : Regular G L s) (ma : ModuleOn G s A) (as' : A ⊆ s)
    (co : Conn Gᶜ A) {u v : V} (hu : u ∈ A) (hv : v ∈ s) (nv : v ∉ A)
    (uv : G.Adj u v) {j : J} (ju : j ∈ L u) (jv : j ∈ L v) : j ∈ common L A := by
  have all : A ⊆ A.filter (fun w => j ∈ L w) := by
    refine co _ (filter_subset _ _) ⟨u,mem_filter.mpr ⟨hu,ju⟩⟩ ?_
    intro x hx y hy e
    obtain ⟨xa,jx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hy,?_⟩
    by_contra jy
    have vx := ma v hv nv u hu x xa uv.symm
    have vy := ma v hv nv u hu y hy uv.symm
    exact e.2 (reg j v hv jv x (as' xa) jx vx y (as' hy) jy vy.symm).symm
  exact mem_common ⟨u,hu⟩ fun _ hw => (mem_filter.mp (all hw)).2

def trim (L : V → Finset J) (R T : Finset J) (v : V) := (L v \ R) ∪ T

theorem trim_union (L : V → Finset J) (R T : Finset J) (ne : D.Nonempty) :
    D.biUnion (trim L R T) = (D.biUnion L \ R) ∪ T := by
  ext j
  simp only [mem_biUnion,trim,mem_union,mem_sdiff]
  obtain ⟨x,hx⟩ := ne
  grind

theorem trim_common (L : V → Finset J) (R T : Finset J) (ne : D.Nonempty) :
    common (trim L R T) D = (common L D \ R) ∪ T := by
  ext j
  have iff' (M : V → Finset J) : j ∈ common M D ↔ ∀ v ∈ D, j ∈ M v :=
    ⟨fun h _ hv => common_mem h hv,mem_common ne⟩
  simp only [mem_union,mem_sdiff,iff',trim]
  obtain ⟨x,hx⟩ := ne
  grind

theorem trim_reg (reg : Regular G L s) (R T : Finset J) :
    Regular G (trim L R T) s := by
  intro j x hx jx y hy jy e z hz jz zx
  simp only [trim,mem_union,mem_sdiff] at jx jy jz
  by_cases jr : j ∈ R
  · exact False.elim (by tauto)
  exact reg j x hx (by tauto) y hy (by tauto) e z hz (by tauto) zx

theorem trim_cuts (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (s : Finset V) {R T : Finset J} (tr : T ⊆ R)
    (eq : T.card = deficit G b L s R) : Cuts G b (trim L R T) s := by
  intro C cs cc
  by_cases ne : C.Nonempty
  · have dis : Disjoint (C.biUnion L \ R) T :=
      disjoint_left.mpr fun _ hj ht => (mem_sdiff.mp hj).2 (tr ht)
    rw [trim_union L R T ne,card_union_of_disjoint dis,eq]
    have h : (∑ v ∈ C, b v) - (C.biUnion L \ R).card ≤ deficit G b L s R :=
      (peak_spec G s (fun E => (∑ v ∈ E, b v) - (E.biUnion L \ R).card)).2 C cs cc
    omega
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp

theorem trim_residual (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (ne : D.Nonempty) {R T : Finset J} (rs : R ⊆ common L D) (tr : T ⊆ R) :
    residual G b (trim L R T) D = residual G b L D := by
  unfold residual deficit
  rw [trim_common L R T ne]
  have eq (C : Finset V) : C.biUnion (trim L R T) \ ((common L D \ R) ∪ T) =
      C.biUnion L \ common L D := by
    by_cases h : C.Nonempty
    · rw [trim_union L R T h]
      ext j
      simp only [mem_sdiff,mem_union]
      have a : j ∈ R → j ∈ common L D := fun k => rs k
      have t : j ∈ T → j ∈ R := fun k => tr k
      tauto
    simp [not_nonempty_iff_eq_empty.mp h]
  simp_rw [eq]

def Alloc (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (s : Finset V)
    (T : Finset V → Finset J) :=
  (∀ D, First G s D → T D ⊆ common L D ∧ (T D).card = residual G b L D) ∧
  ∀ A, First G s A → ∀ B, First G s B → A ≠ B → Link G A B → Disjoint (T A) (T B)

def pieces (G : SimpleGraph V) (s : Finset V) := s.powerset.filter (Comp G s)

theorem piece_mem : A ∈ pieces G s ↔ Comp G s A :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩

theorem co_join (i j : pieces Gᶜ s) (ne : i ≠ j) (u) (hu : u ∈ i.val)
    (v) (hv : v ∈ j.val) : G.Adj u v := by
  have ci := piece_mem.mp i.property
  have cj := piece_mem.mp j.property
  have out : v ∉ i.val := fun h => ne (Subtype.ext (ci.unique cj h hv))
  by_contra e
  exact out (ci.2.2.2 u hu v (cj.1 hv) ⟨by rintro rfl; contradiction,e⟩)

theorem distribute (cut : Cuts G b L s) :
    ∃ T : pieces Gᶜ s → Finset J, (∀ i, T i ⊆ common L i.val ∧
      (T i).card = residual G b L i.val) ∧ ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  apply hall_copies (fun i : pieces Gᶜ s => common L i.val) (fun i => residual G b L i.val)
  intro K
  let B := K.biUnion fun i => common L i.val
  refine cut_sum (I := pieces Gᶜ s) (G := G) (b := b) (L := L) (s := s) (fun i => i.val)
    (fun i => common L i.val) K (fun i _ => (piece_mem.mp i.property).1)
    (fun i _ j _ => co_join i j) B ?_ ?_
  · intro C cs cc
    have sub : C.biUnion L ⊆ B ∪ (C.biUnion L \ B) := by intro j hj; simp only [mem_union,mem_sdiff]; tauto
    exact (cut C cs cc).trans ((card_le_card sub).trans (card_union_le _ _))
  exact fun i hi _ _ _ _ hj => mem_biUnion.mpr ⟨i,hi,hj⟩

theorem combine {H : SimpleGraph V} (partitions : ∀ A, Comp H s A →
    ∀ D, ∀ a ∈ D, a ∈ A → (First G s D ↔ First G A D))
    (P : pieces H s → Finset V → Finset J)
    (ok : ∀ i, Alloc G b L i.val (P i))
    (cross : ∀ i j, i ≠ j → ∀ A, First G i.val A → ∀ B, First G j.val B →
      Link G A B → Disjoint (P i A) (P j B)) :
    ∃ T, Alloc G b L s T := by
  have exists_piece (D) (h : First G s D) : ∃ i : pieces H s, First G i.val D := by
    obtain ⟨x,hx⟩ := h.1.ne
    have c := component H (h.1.sub hx)
    exact ⟨⟨_,piece_mem.mpr c⟩,(partitions _ c D x hx (root_mem (h.1.sub hx))).mp h⟩
  let T D := if h : First G s D then P (exists_piece D h).choose D else ∅
  have info D (h : First G s D) : ∃ i, First G i.val D ∧ T D = P i D :=
    ⟨_,(exists_piece D h).choose_spec,dite_eq_left h⟩
  refine ⟨T,?_,?_⟩
  · intro D h
    obtain ⟨i,k,e⟩ := info D h
    rw [e]
    exact (ok i).1 D k
  intro A ha B hb ne link
  obtain ⟨i,u,eu⟩ := info A ha
  obtain ⟨j,v,ev⟩ := info B hb
  rw [eu,ev]
  by_cases e : i = j
  · subst j; exact (ok i).2 A u B v ne link
  exact cross i j e A u B v link

theorem allocate (s : Finset V) (L : V → Finset J) (reg : Regular G L s)
    (cut : Cuts G b L s) : ∃ T, Alloc G b L s T := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases c : Conn G s
    · by_cases d : Conn Gᶜ s
      · have eq (D) (h : First G s D) : D = s :=
          Subset.antisymm h.1.sub (h.2 s ⟨Subset.refl _,h.1.ne.mono h.1.sub,
            module_self _ _,c,d⟩ h.1.sub)
        obtain ⟨T,sub,num⟩ := exists_subset_card_eq (deficit_le cut (Subset.refl _) (common L s))
        exact ⟨fun _ => T,fun D h => by rw [eq D h]; exact ⟨sub,num⟩,
          fun A ha B hb ne => (ne ((eq A ha).trans (eq B hb).symm)).elim⟩
      obtain ⟨T,ts,dis⟩ := distribute cut
      let R (i : pieces Gᶜ s) := common L i.val
      let M (i : pieces Gᶜ s) := trim L (R i) (T i)
      have aux (i : pieces Gᶜ s) : ∃ P, Alloc G b (M i) i.val P := by
        have k := piece_mem.mp i.property
        have lt : i.val ⊂ s := ⟨k.1,fun h => d (Subset.antisymm k.1 h ▸ k.2.2.1)⟩
        exact ih _ lt _ (trim_reg (Uniform.sub reg k.1) _ _)
          (trim_cuts G b L _ (ts i).1 (ts i).2)
      choose P hp using aux
      have supply (i : pieces Gᶜ s) (A) (ha : First G i.val A) :
          P i A ⊆ (common L A \ R i) ∪ T i := by
        rw [← trim_common L (R i) (T i) ha.1.ne]
        exact ((hp i).1 A ha).1
      have valid (i : pieces Gᶜ s) : Alloc G b L i.val (P i) := by
        refine ⟨?_,(hp i).2⟩
        intro A ha
        have rs : R i ⊆ common L A := common_sub ha.1.ne ha.1.sub
        exact ⟨(supply i A ha).trans (union_subset sdiff_subset ((ts i).1.trans rs)),
          (((hp i).1 A ha).2).trans (trim_residual G b L ha.1.ne rs (ts i).1)⟩
      refine combine (H := Gᶜ) (fun _ k _ _ hx hy =>
        first_compl.trans ((first_comp k hx hy).trans first_compl.symm)) P valid ?_
      intro i j ne A ha B hb link
      obtain ⟨u,hu,v,hv,uv⟩ := link
      have force (i j : pieces Gᶜ s) (ne : i ≠ j) (A) (ha : First G i.val A)
          (u) (hu : u ∈ A) (v) (hv : v ∈ j.val) (uv : G.Adj u v)
          (t) (ta : t ∈ P i A) (tv : t ∈ L v) : t ∈ T i := by
        have ci := piece_mem.mp i.property
        have cj := piece_mem.mp j.property
        have md : ModuleOn G s i.val := by simpa using ci.md.compl
        have all := shared reg md ci.1 ci.2.2.1 (ha.1.sub hu) (cj.1 hv)
          (fun vi => ne (Subtype.ext (ci.unique cj vi hv))) uv
          (common_mem (((valid i).1 A ha).1 ta) hu) tv
        exact (mem_union.mp (supply i A ha ta)).resolve_left fun k => (mem_sdiff.mp k).2 all
      exact disjoint_left.mpr fun t ta tb => disjoint_left.mp (dis i j ne)
        (force i j ne A ha u hu v (hb.1.sub hv) uv t ta (common_mem (((valid j).1 B hb).1 tb) hv))
        (force j i ne.symm B hb v hv u (ha.1.sub hu) uv.symm t tb
          (common_mem (((valid i).1 A ha).1 ta) hu))
    have aux (i : pieces G s) : ∃ P, Alloc G b L i.val P := by
      have k := piece_mem.mp i.property
      have lt : i.val ⊂ s := ⟨k.1,fun h => c (Subset.antisymm k.1 h ▸ k.2.2.1)⟩
      exact ih _ lt _ (Uniform.sub reg k.1) fun C cs => cut C (cs.trans k.1)
    choose P hp using aux
    refine combine (H := G) (fun _ k _ _ hx hy => first_comp k hx hy) P hp ?_
    intro i j ne A ha B hb link
    obtain ⟨u,hu,v,hv,uv⟩ := link
    have ci := piece_mem.mp i.property
    have cj := piece_mem.mp j.property
    exact (ne (Subtype.ext (ci.unique cj
      (ci.2.2.2 u (ha.1.sub hu) v (cj.1 (hb.1.sub hv)) uv) (hb.1.sub hv)))).elim

/-- Lemma 3.1. Token identities are the elements of the lists. -/
theorem tokens (s : Finset V) (L : V → Finset J)
    (modules : ∀ j a, a ∈ s → j ∈ L a → ModuleOn G s (part G (s.filter fun v => j ∈ L v) a))
    (cut : Cuts G b L s) : ∃ T, Alloc G b L s T :=
  by
    refine allocate s L (components_iff.mpr ?_) cut
    intro j a ha ja
    convert modules j a ha ja using 2
    ext
    simp
end PFive
