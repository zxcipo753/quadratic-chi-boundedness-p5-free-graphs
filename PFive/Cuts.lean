module

public import PFive.Sync
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive

variable {V J I : Type} {G : SimpleGraph V} {s D : Finset V}
  {b : V → ℕ} {L : V → Finset J}

def common (L : V → Finset J) (D : Finset V) :=
  (D.biUnion L).filter fun j => ∀ v ∈ D, j ∈ L v

theorem common_mem {j : J} (h : j ∈ common L D) {v : V} (hv : v ∈ D) : j ∈ L v :=
  (mem_filter.mp h).2 v hv

theorem mem_common {j : J} (ne : D.Nonempty) (h : ∀ v ∈ D, j ∈ L v) : j ∈ common L D :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ne.choose_spec,h _ ne.choose_spec⟩,h⟩

theorem common_sub (ne : D.Nonempty) (ds : D ⊆ s) : common L s ⊆ common L D :=
  fun _ hj => mem_common ne fun _ hv => common_mem hj (ds hv)

def deficit (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (D : Finset V) (R : Finset J) :=
  peak G D fun C => (∑ v ∈ C, b v) - (C.biUnion L \ R).card

def residual (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (D : Finset V) :=
  deficit G b L D (common L D)

def Cuts (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (s : Finset V) :=
  ∀ C ⊆ s, Clique G C → ∑ v ∈ C, b v ≤ (C.biUnion L).card

def Regular (G : SimpleGraph V) (L : V → Finset J) (s : Finset V) :=
  Uniform G s (fun v j => j ∈ L v)

theorem witness (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (D : Finset V) (R : Finset J) :
    ∃ C ⊆ D, Clique G C ∧ ∑ v ∈ C, b v = deficit G b L D R + (C.biUnion L \ R).card := by
  by_cases z : deficit G b L D R = 0
  · exact ⟨∅,empty_subset _,emptyClique,by simp [z]⟩
  obtain ⟨C,cs,cc,eq⟩ := (peak_spec G D
    (fun C => (∑ v ∈ C, b v) - (C.biUnion L \ R).card)).1
  change (∑ v ∈ C, b v) - (C.biUnion L \ R).card = deficit G b L D R at eq
  exact ⟨C,cs,cc,by omega⟩

theorem deficit_le (cut : Cuts G b L s) (ds : D ⊆ s) (R : Finset J) :
    deficit G b L D R ≤ R.card := by
  obtain ⟨C,cd,cc,eq⟩ := witness G b L D R
  have le := cut C (cd.trans ds) cc
  have sub : C.biUnion L ⊆ R ∪ (C.biUnion L \ R) := by intro j hj; simp only [mem_union,mem_sdiff]; tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem residual_single (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (v : V) :
    residual G b L {v} = b v := by
  have eq : common L {v} = L v := by ext; simp [common]
  unfold residual deficit
  rw [eq]
  apply le_antisymm
  · apply Finset.sup_le
    intro C hc
    have le := mem_powerset.mp (mem_filter.mp hc).1
    refine (Nat.sub_le _ _).trans ?_
    simpa using sum_le_sum_of_subset_of_nonneg (f := b) le (by intros; omega)
  have h := (peak_spec G {v} (fun C => (∑ u ∈ C, b u) - (C.biUnion L \ L v).card)).2
    {v} (Subset.refl _) (singleClique v)
  simpa [peak] using h

/-- Pull a clique of blocks back to witnessing cliques. The common
pool may vary with the block. -/
theorem cut_sum (Y : I → Finset V) (R : I → Finset J) (K : Finset I)
    (sub : ∀ i ∈ K, Y i ⊆ s)
    (join : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ u ∈ Y i, ∀ v ∈ Y j, G.Adj u v)
    (B : Finset J)
    (bound : ∀ C ⊆ s, Clique G C → ∑ v ∈ C, b v ≤ B.card + (C.biUnion L \ B).card)
    (allow : ∀ i ∈ K, ∀ v ∈ Y i, ∀ j ∈ L v, j ∈ R i → j ∈ B) :
    ∑ i ∈ K, deficit G b L (Y i) (R i) ≤ B.card := by
  choose C cs cc eq using fun i => witness G b L (Y i) (R i)
  have cross (i) (hi : i ∈ K) (j) (hj : j ∈ K) (ne : i ≠ j)
      (u) (hu : u ∈ C i) (v) (hv : v ∈ C j) :=
    join i hi j hj ne u (cs i hu) v (cs j hv)
  have dis : Set.PairwiseDisjoint (K : Set I) C := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun u hu hv => (cross i hi j hj ne u hu u hv).ne rfl
  have cl : Clique G (K.biUnion C) := by
    intro u hu v hv ne
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,vj⟩ := mem_biUnion.mp hv
    by_cases ij : i = j
    · subst j; exact cc i u ui v vj ne
    exact cross i hi j hj ij u ui v vj
  have bs : K.biUnion C ⊆ s := by
    intro u hu
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    exact sub i hi (cs i ui)
  let M (i) := (C i).biUnion L \ R i
  have ub : (K.biUnion C).biUnion L \ B ⊆ K.biUnion M := by
    intro j hj
    obtain ⟨hits,nb⟩ := mem_sdiff.mp hj
    obtain ⟨u,hu,ju⟩ := mem_biUnion.mp hits
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,ui,ju⟩,
      fun r => nb (allow i hi u (cs i ui) j ju r)⟩⟩
  have h := bound _ bs cl
  rw [sum_biUnion dis] at h
  simp_rw [eq] at h
  rw [sum_add_distrib] at h
  exact Nat.le_of_add_le_add_right (h.trans (Nat.add_le_add_left
    ((card_le_card ub).trans card_biUnion_le) _))

theorem hall_copies [Fintype I] (N : I → Finset J) (d : I → ℕ)
    (cuts : ∀ K, ∑ i ∈ K, d i ≤ (K.biUnion N).card) :
    ∃ T : I → Finset J, (∀ i, T i ⊆ N i ∧ (T i).card = d i) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  let W := (i : I) × Fin (d i)
  let B (w : W) := N w.1
  have hall (S : Finset W) : S.card ≤ (S.biUnion B).card := by
    let K := S.image Sigma.fst
    have sub : S ⊆ K.sigma (fun i => (univ : Finset (Fin (d i)))) :=
      fun w hw => mem_sigma.mpr ⟨mem_image_of_mem _ hw,mem_univ _⟩
    have le := card_le_card sub
    rw [card_sigma] at le
    simp only [card_univ,Fintype.card_fin] at le
    refine (le.trans (cuts K)).trans (card_le_card ?_)
    intro j hj
    obtain ⟨i,hi,ji⟩ := mem_biUnion.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨w,hw,ji⟩
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let g (i : I) (k : Fin (d i)) := f ⟨i,k⟩
  refine ⟨fun i => univ.image (g i),fun i => ⟨?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact hf ⟨i,k⟩
  · have ginj : Function.Injective (g i) := by
      intro a b h
      have e : (Sigma.mk i a : W) = ⟨i,b⟩ := inj h
      simpa using e
    rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin]
  intro i j ne
  apply disjoint_left.mpr
  intro t hi hj
  obtain ⟨a,_,ea⟩ := mem_image.mp hi
  obtain ⟨b,_,eb⟩ := mem_image.mp hj
  exact ne (congrArg Sigma.fst (inj (ea.trans eb.symm)))

end PFive
