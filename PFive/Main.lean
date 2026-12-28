module

public import PFive.Lists

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

variable [Fintype V]

theorem weighted (free : Free G) (b : V → ℕ) : Bound G b := by
  generalize eq : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n rec =>
    obtain ⟨Q,_,cl,mx⟩ := (peak_spec G univ (fun C => ∑ v ∈ C, b v)).1
    let A (q : V) := ({q} : Finset V) ×ˢ range (b q)
    have sizes (q) : (A q).card = b q := by simp [A]
    have dis : Set.PairwiseDisjoint (Q : Set V) A := by
      intro q _ t _ ne
      exact disjoint_left.mpr fun _ a z =>
        ne ((mem_singleton.mp (mem_product.mp a).1).symm.trans
          (mem_singleton.mp (mem_product.mp z).1))
    obtain ⟨P,ok,sub⟩ := pool (list_rows (b := b) free cl mx (fun q _ => sizes q) dis) free
      (by
        intro W inst H lt fr d
        rw [card_univ,eq] at lt
        exact rec _ lt fr d rfl)
    intro K B le
    let : DecidableEq (V × ℕ) := fun _ _ => Classical.propDecidable _
    let C := square (Q.biUnion A)
    have cap : C.card = weight G univ b ^ 2 := by
      unfold C
      rw [sq_card,card_biUnion dis]
      simp_rw [sizes]
      rw [mx]
      rfl
    obtain ⟨f,hf,sep⟩ := rename_palette C B (cap.trans_le le)
    have incl v : lists G Q A v ⊆ Q.biUnion A := by
      intro j hj
      obtain ⟨q,hq,iq⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,iq⟩
    have good v := hf (P v) ((sub v).trans (product_subset_product (incl v) (incl v)))
    exact ⟨fun v => f (P v),⟨fun v hv => (good v).2.trans (ok.1 v hv),
      fun u hu v hv uv => sep _ _ (ok.2 u hu v hv uv)⟩,fun v => (good v).1⟩

/-- Theorem 1.1. Labels may come from any type. The sets off Q are ignored. -/
theorem integral (free : Free G) (b : V → ℕ) (Q : Finset V) (cl : Clique G Q)
    (mx : ∑ q ∈ Q, b q = weight G univ b) (A : V → Finset J)
    (sizes : ∀ q ∈ Q, (A q).card = b q) (dis : Set.PairwiseDisjoint (Q : Set V) A) :
    (∃ P, Multi G univ (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ square (lists G Q A v)) ∧
    multiChi G (fun v => b v ^ 2) ≤ weight G univ b ^ 2 := by
  refine ⟨pool (list_rows free cl mx sizes dis) free (fun _ _ _ _ fr d => weighted fr d),?_⟩
  obtain ⟨P,hp,sub⟩ := weighted free b ℕ (range (weight G univ b ^ 2)) (by simp)
  simpa using multi_le hp _ sub

/-- Corollary 1.2. The chromatic number is the least size of a finite
palette supporting a proper vertex coloring. -/
theorem quadratic (free : Free G) : chi G ≤ omega G ^ 2 := by
  obtain ⟨P,hp,sub⟩ := weighted free (fun _ => 1) ℕ (range (omega G ^ 2))
    (by rw [unit_weight,card_range])
  simp only [one_pow] at hp
  simpa using ordinary_le hp sub
end PFive
