module

public import PFive.Numbers
public import PFive.Ramsey
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

theorem stable_compl (G : SimpleGraph V) : Stable Gᶜ = Clique G := by
  funext C
  apply propext
  constructor
  · intro h x hx y hy ne
    exact Classical.byContradiction fun na => h x hx y hy ⟨ne,na⟩
  intro h x hx y hy e
  exact e.2 (h x hx y hy e.1)

theorem clique_compl (G : SimpleGraph V) : Clique Gᶜ = Stable G := by
  rw [← stable_compl,compl_compl]

theorem noPath (small : ∀ S, Stable G S → S.card ≤ 2) : Free G := by
  intro a b c d e ab bc cd _ ac ad ae _ be ce
  have ne : a ≠ c := by intro h; rw [h] at ad; contradiction
  have ne' : a ≠ e := by intro h; subst e; exact be ab.symm
  have ne'' : c ≠ e := by intro h; subst e; contradiction
  have st : Stable G {a,c,e} := by
    have ca : ¬ G.Adj c a := fun h => ac h.symm
    have ea : ¬ G.Adj e a := fun h => ae h.symm
    have ec : ¬ G.Adj e c := fun h => ce h.symm
    simp [Stable,ca,ac,ea,ae,ec,ce]
  have bound := small _ st
  simp [ne,ne',ne''] at bound

theorem small_graph (k : ℕ) (hk : 12 ≤ k) :
    ∃ F : SimpleGraph (Fin ((2 ^ k)^2)), Free F ∧
      (∀ S, Stable F S → S.card ≤ 2) ∧ (∀ S, Clique F S → S.card < 256 * k * 2 ^ k) := by
  obtain ⟨T,a,b⟩ := ramsey k hk
  have ss : ∀ S, Stable Tᶜ S → S.card ≤ 2 := by rw [stable_compl]; exact a
  exact ⟨Tᶜ,noPath ss,ss,by rw [clique_compl]; exact b⟩

open Real
/-- Choose a square index so the elementary inequality log n ≤ n - 1
absorbs the logarithmic factor and any fixed additive constant. -/
theorem large_index (ε M : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 12 ≤ k ∧ log (512 * (k:ℝ)) + M < ε * (k * log 2) := by
  have pl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 512 (max M (4 / (ε * log 2))))
  obtain ⟨n1,hm,h⟩ := (show (512 : ℝ) < n ∧ M < n ∧ 4 / (ε * log 2) < n by
    simpa [max_lt_iff] using hn)
  have np : 0 < (n : ℝ) := by linarith
  have u := (div_lt_iff₀ (mul_pos he pl)).mp h
  refine ⟨n^2,?_,?_⟩
  · exact_mod_cast (show (12:ℝ) ≤ (n:ℝ)^2 by nlinarith)
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos np,log_le_sub_one_of_pos (show (0:ℝ) < 512 by norm_num),
    mul_lt_mul_of_pos_left u np]


theorem color_count [Fintype V] (small : ∀ S, Stable G S → S.card ≤ 2) :
    Fintype.card V ≤ 2 * chi G := by
  obtain ⟨f,hf⟩ := optimal G
  let B (i : Fin (chi G)) := univ.filter fun v => f v = i
  have cov : (univ : Finset V) ⊆ univ.biUnion B :=
    fun v hv => mem_biUnion.mpr ⟨f v,mem_univ _,mem_filter.mpr ⟨hv,rfl⟩⟩
  have st (i) : Stable G (B i) := by
    intro u hu v hv uv
    exact hf _ _ uv ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  rw [← card_univ]
  refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => small (B i) (st i))

/-- Proposition A.1, including negative real exponents. -/
theorem sharp (d K : ℝ) (hd' : d < 2) (hkpos : 0 < K) :
    ∃ (W : Type) (_inst : Fintype W) (H : SimpleGraph W),
      1 ≤ Fintype.card W ∧ Free H ∧ K * (omega H : ℝ) ^ d < chi H := by
  let e := max d 0
  have hd : 0 ≤ e := le_max_right _ _
  have he : e < 2 := max_lt hd' (by norm_num)
  obtain ⟨k,hk,est⟩ := large_index ((2-e)/2) ((log K + log 2)/2) (by linarith)
  obtain ⟨H,h,ss,cs⟩ := small_graph k hk
  let W := Fin ((2^k)^2)
  have kp : 12 ≤ (k:ℝ) := by exact_mod_cast hk
  have kz : 0 < (k:ℝ) := by linarith
  have size : (Fintype.card W : ℝ) = ((2:ℝ)^k)^2 := by simp [W]
  have nv : 1 ≤ Fintype.card W := by
    rw [show Fintype.card W = (2 ^ k)^2 from Fintype.card_fin _]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ : Finset W).card by rw [card_univ]; exact nv)
  have low : 1 ≤ omega H := by
    simpa [omega] using (peak_spec H univ Finset.card).2 {v} (singleton_subset_iff.mpr hv) (singleClique v)
  have o : 1 ≤ (omega H : ℝ) := by exact_mod_cast low
  have op : 0 < (omega H : ℝ) := by linarith
  obtain ⟨C,_,hc,ec⟩ := (peak_spec H univ Finset.card).1
  have ou : (omega H : ℝ) ≤ 512 * k * 2^k := by
    unfold omega
    rw [← ec]
    have l : (C.card : ℝ) < 256 * k * 2^k := by exact_mod_cast cs C hc
    linarith [Nat.cast_nonneg (α := ℝ) C.card]
  have main : K * (2 * (omega H : ℝ) ^ e) < Fintype.card W := by
    rw [size,← log_lt_log_iff (by positivity) (by positivity),log_mul hkpos.ne'
      (by positivity),log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),log_rpow op,log_pow,log_pow]
    have u := log_le_log op ou
    rw [log_mul (by positivity) (by positivity),log_pow] at u
    have lp := log_nonneg (show (1:ℝ) ≤ 512 * k by linarith)
    push_cast
    linarith [mul_le_mul_of_nonneg_left u hd, mul_le_mul_of_nonneg_right he.le lp]
  have count : (Fintype.card W : ℝ) ≤ 2 * (chi H : ℝ) := by exact_mod_cast color_count ss
  refine ⟨W,inferInstance,H,nv,h,?_⟩
  have le := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le o (show d ≤ e from le_max_left _ _)) hkpos.le
  linarith
end PFive
