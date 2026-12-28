module

public import PFive.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive

/-- Events observable from variables in a given set. The independence
law concerns arbitrary events in disjoint collections of variables.
Only finite additivity is needed. -/
structure Experiment (Ω J : Type) where
  prob : Set Ω → ℝ
  observable : Set J → Set Ω → Prop
  full : prob Set.univ = 1
  top : ∀ U, observable U Set.univ
  mono : ∀ {U V A}, U ⊆ V → observable U A → observable V A
  diff : ∀ {U A B}, observable U A → observable U B → observable U (A \ B)
  nonneg : ∀ {U A}, observable U A → 0 ≤ prob A
  split : ∀ {U A B}, observable U A → observable U B →
    prob A = prob (A \ B) + prob (A ∩ B)
  independent : ∀ {U V A B}, Disjoint U V → observable U A → observable V B →
    prob (A ∩ B) = prob A * prob B

variable {Ω J I : Type}
def avoiding (A : I → Set Ω) (S : Finset I) : Set Ω := {w | ∀ i ∈ S, w ∉ A i}

/-- Lemma A.2. Supports and outcome spaces can be infinite. -/
theorem avoidance (P : Experiment Ω J) (F : Finset I) (U : I → Set J)
    (A : I → Set Ω) (x : I → ℝ)
    (obs : ∀ i ∈ F, P.observable (U i) (A i))
    (hx : ∀ i ∈ F, 0 ≤ x i ∧ x i < 1)
    (criterion : ∀ i ∈ F, P.prob (A i) ≤
      x i * ∏ j ∈ F.filter (fun j => j ≠ i ∧ ¬ Disjoint (U i) (U j)), (1 - x j)) :
    0 < P.prob (avoiding A F) := by
  let M (S) := P.prob (avoiding A S)
  let q (i) := 1 - x i
  have qp (i) (hi : i ∈ F) : 0 < q i := sub_pos.mpr (hx i hi).2
  have eq (i) (S) : avoiding A (insert i S) = avoiding A S \ A i := by
    ext w
    simp [avoiding, and_comm]
  have meas (S : Finset I) (sf : S ⊆ F) (V : Set J) (uv : ∀ i ∈ S, U i ⊆ V) :
      P.observable V (avoiding A S) := by
    induction S using Finset.induction_on with
    | empty => simpa [avoiding] using P.top V
    | @insert i S _ ih =>
      rw [eq]
      exact P.diff (ih (fun j hj => sf (mem_insert_of_mem hj))
        fun j hj => uv j (mem_insert_of_mem hj))
        (P.mono (uv i (mem_insert_self _ _)) (obs i (sf (mem_insert_self _ _))))
  have split (S : Finset I) (sf : S ⊆ F) (i) (hi : i ∈ F) :
      M S = M (insert i S) + P.prob (avoiding A S ∩ A i) := by
    unfold M
    rw [eq]
    exact P.split (meas S sf Set.univ fun _ _ => Set.subset_univ _)
      (P.mono (Set.subset_univ _) (obs i hi))
  have bound (S : Finset I) (sf : S ⊆ F) (T : Finset I) (ts : T ⊆ S) :
      M T * ∏ j ∈ S \ T, q j ≤ M S := by
    induction S using Finset.strongInductionOn generalizing T with
    | _ S ih =>
      by_cases st : S ⊆ T
      · simp [Subset.antisymm ts st]
      obtain ⟨i,hi,nt⟩ := not_subset.mp st
      let R := S.erase i
      let D := R.filter (fun j => ¬ Disjoint (U i) (U j))
      let H := R \ D
      have rs : R ⊂ S := erase_ssubset hi
      have rf := rs.1.trans sf
      have dr : D ⊆ R := filter_subset _ _
      have tr : T ⊆ R := subset_erase.mpr ⟨ts,nt⟩
      have hr : H ⊆ R := sdiff_subset
      have lower : M H * ∏ j ∈ D, q j ≤ M R := by
        have de : R \ H = D := by ext; simp [H,D]
        simpa only [de] using ih R rs rf H hr
      have mh := meas H (hr.trans rf) (U i)ᶜ (by
        intro j hj a ha hai
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr
          ⟨hr hj,fun h => Set.disjoint_left.mp h hai ha⟩))
      have ind : P.prob (avoiding A H ∩ A i) = M H * P.prob (A i) :=
        P.independent (by exact disjoint_compl_left) mh (obs i (sf hi))
      have mr := meas R rf Set.univ fun _ _ => Set.subset_univ _
      have ma := P.mono (Set.subset_univ _) (obs i (sf hi))
      have mh' := P.mono (Set.subset_univ _) mh
      have inter {B C} (hb : P.observable Set.univ B) (hc : P.observable Set.univ C) :
          P.observable Set.univ (B ∩ C) := by
        rw [show B ∩ C = B \ (B \ C) by ext; simp]
        exact P.diff hb (P.diff hb hc)
      have mon : avoiding A R ∩ A i ⊆ avoiding A H ∩ A i :=
        fun _ h => ⟨fun j hj => h.1 j (hr hj),h.2⟩
      have le := P.split (inter mh' ma) (inter mr ma)
      rw [Set.inter_eq_self_of_subset_right mon] at le
      have nn := P.nonneg (P.diff (inter mh' ma) (inter mr ma))
      have step : M R - M S ≤ M H * P.prob (A i) := by
        have l := split R rf i (sf hi)
        rw [show insert i R = S from insert_erase hi] at l
        linarith
      let N := F.filter (fun j => j ≠ i ∧ ¬ Disjoint (U i) (U j))
      have dn : D ⊆ N := by
        intro j hj
        obtain ⟨jr,dep⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨rf jr,(mem_erase.mp jr).1,dep⟩
      have prodle : ∏ j ∈ N, q j ≤ ∏ j ∈ D, q j := by
        rw [← prod_sdiff dn]
        refine mul_le_of_le_one_left (prod_nonneg fun j hj => (qp j (rf (dr hj))).le) ?_
        calc
          _ ≤ ∏ _j ∈ N \ D, (1 : ℝ) := Finset.prod_le_prod₀
            (fun j hj => (qp j (mem_filter.mp (mem_sdiff.mp hj).1).1).le)
            (fun j hj => sub_le_self _ (hx j (mem_filter.mp (mem_sdiff.mp hj).1).1).1)
          _ = 1 := prod_const_one
      have crit : P.prob (A i) ≤ x i * ∏ j ∈ D, q j :=
        (criterion i (sf hi)).trans (mul_le_mul_of_nonneg_left prodle (hx i (sf hi)).1)
      have one : M R * q i ≤ M S := by
        have l := step.trans (mul_le_mul_of_nonneg_left crit (P.nonneg mh))
        change M R * (1 - x i) ≤ M S
        nlinarith [mul_le_mul_of_nonneg_right lower (hx i (sf hi)).1]
      have de : S \ T = insert i (R \ T) := by ext; simp [R]; grind
      rw [de,prod_insert (by simp [R]),mul_comm (q i),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih R rs rf T tr) (qp i (sf hi)).le).trans one
  have init : M ∅ = 1 := by simpa [M,avoiding] using P.full
  exact lt_of_lt_of_le (mul_pos (by rw [init]; norm_num)
    (prod_pos fun i hi => qp i (mem_sdiff.mp hi).1)) (bound F (Subset.refl F) ∅ (empty_subset _))
end PFive
