module

public import PFive.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s A B D X Y : Finset V} {a : V}

def First (G : SimpleGraph V) (s D : Finset V) :=
  Stop G s D ∧ ∀ X, Stop G s X → D ⊆ X → X ⊆ D

def PredStop (G : SimpleGraph V) (s X D : Finset V) :=
  Stop G s X ∧ Stop G s D ∧ D ⊂ X ∧
    ∀ Y, Stop G s Y → D ⊂ Y → Y ⊂ X → False

theorem Stop.down (h : Stop G s D) (ds : D ⊆ A) (as' : A ⊆ s) : Stop G A D :=
  ⟨ds,h.ne,h.md.sub as',h.bi⟩

theorem Stop.up (h : Stop G A D) (as' : A ⊆ s) (ma : ModuleOn G s A) : Stop G s D :=
  ⟨h.sub.trans as',h.ne,ma.trans h.md h.sub,h.bi⟩

theorem first_partition (G : SimpleGraph V) (s : Finset V) : Partition s (First G s) := by
  refine ⟨fun _ h => ⟨h.1.sub,h.1.ne⟩,?_,?_⟩
  · intro a ha
    let F := s.powerset.filter fun D => Stop G s D ∧ a ∈ D
    have mem (D) (h : Stop G s D) (ad : a ∈ D) : D ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr h.sub,h,ad⟩
    obtain ⟨D,hd,mx⟩ := exists_max_image F Finset.card
      ⟨_,mem _ (stop_single G ha) (mem_singleton_self _)⟩
    obtain ⟨st,ad⟩ := (mem_filter.mp hd).2
    refine ⟨D,⟨st,?_⟩,ad⟩
    intro X hx dx
    exact (eq_of_subset_of_card_le dx (mx X (mem X hx (dx ad)))).ge
  intro A h B k a ha hb
  rcases h.1.strong k.1.md k.1.sub ha hb with t|t
  · exact Subset.antisymm t (h.2 B k.1 t)
  · exact Subset.antisymm (k.2 A h.1 t) t

theorem first_comp (c : Comp G s A) (ad : a ∈ D) (aa : a ∈ A) :
    First G s D ↔ First G A D := by
  constructor
  · intro h
    exact ⟨h.1.down (h.1.bi.1.into c h.1.sub aa ad) c.1,
      fun _ k => h.2 _ (k.up c.1 c.md)⟩
  intro h
  exact ⟨h.1.up c.1 c.md,fun _ k sub =>
    h.2 _ (k.down (k.bi.1.into c k.sub aa (sub ad)) c.1) sub⟩

theorem Stop.compl (h : Stop G s D) : Stop Gᶜ s D :=
  ⟨h.sub,h.ne,h.md.compl,h.bi.2,by simpa using h.bi.1⟩

theorem first_compl : First G s D ↔ First Gᶜ s D := by
  have f {H : SimpleGraph V} (k : First H s D) : First Hᶜ s D :=
    ⟨k.1.compl,fun _ h => k.2 _ (by simpa using h.compl)⟩
  exact ⟨f,fun h => by simpa using f h⟩

theorem row_restriction (h : Free G) (q : Clique G X) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (hs : A ⊆ row G s i) (ha : a ∈ A) (ja : ¬ G.Adj j a) :
    ModuleOn G A (part G (row G A j) a) :=
  by
    convert components_iff.mp ((row_uniform h q hi s).sub hs) ⟨j,hj⟩ a ha ja using 2
    ext
    simp [row]

theorem row_transfer {i j : V} (h : Free G) (q : Clique G X) (hi : i ∈ X) (hj : j ∈ X)
    (d : Stop G (row G s i) D) (sub : D ⊆ row G s j) : Stop G (row G s j) D := by
  obtain ⟨x,hx⟩ := d.ne
  let T := row G (row G s j) i
  have dt : D ⊆ T := fun v hv => mem_filter.mpr ⟨sub hv,(mem_filter.mp (d.sub hv)).2⟩
  have tj : T ⊆ row G s j := filter_subset _ _
  have ti : T ⊆ row G s i := by
    intro v hv
    obtain ⟨vj,vi⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp vj).1,vi⟩
  have c := component G (dt hx)
  have sub' := d.bi.1.into c dt (root_mem (dt hx)) hx
  exact (d.down sub' (c.1.trans ti)).up (c.1.trans tj)
    (row_restriction h q hj hi (Subset.refl _) (sub hx) (mem_filter.mp (d.sub hx)).2)

/-- Lemma 2.3. A label is represented by its owner. Distinct labels
of the same owner use identical rows. -/
theorem sync {i j : V} (h : Free G) (q : Clique G A) (hi : i ∈ A) (hj : j ∈ A) :
    (Stop G (row G s i) D → (Stop G (row G s j) D ↔ D ⊆ row G s j)) ∧
    (PredStop G (row G s i) X D →
      (PredStop G (row G s j) X D ↔ X ⊆ row G s j)) := by
  refine ⟨fun d => ⟨Stop.sub,row_transfer h q hi hj d⟩,?_⟩
  intro p
  refine ⟨fun t => t.1.sub,fun sub => ⟨row_transfer h q hi hj p.1 sub,
    row_transfer h q hi hj p.2.1 (p.2.2.1.1.trans sub),p.2.2.1,?_⟩⟩
  intro Y y dy yx
  exact p.2.2.2 Y (row_transfer h q hj hi y (yx.1.trans p.1.sub)) dy yx

end PFive
