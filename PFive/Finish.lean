module

public import PFive.Advance

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

theorem finish (rows : Rows G b L s) (st : State G b L s F) (last : ∀ p ∈ F, p.node.card ≤ 1) :
    ∃ P, Multi G s (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ square (L v) := by
  have aux (v : V) : ∃ P : Finset (J × J), (v ∈ s → P.card = b v ^ 2) ∧ P ⊆ square (L v) ∧
      ∀ c ∈ P, ∃ p ∈ F, p.node = {v} ∧ Allowed L p v c := by
    by_cases vs : v ∈ s
    · by_cases z : (L v).Nonempty
      · obtain ⟨p,hp,vp,_⟩ := st.cover v vs _ z.choose_spec
        have e : p.node = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr vp)
          (by rw [card_singleton]; exact last p hp)).symm
        obtain ⟨P,num,sub,src⟩ := supply st hp (fun q hq => by rw [e,card_singleton]; exact last q hq)
        rw [e,residual_single] at num
        rw [e] at sub src
        refine ⟨P,fun _ => num,sub.trans (product_subset_product
          (fun _ h => common_mem h (mem_singleton_self _))
          (fun _ h => common_mem h (mem_singleton_self _))),?_⟩
        intro c hc
        obtain ⟨q,hq,eq,cq⟩ := src c hc
        exact ⟨q,hq,eq,by rw [eq]; simp,((st.good.1 q hq).color cq).1,
          common_mem (mem_product.mp (sub hc)).2 (mem_singleton_self _),fun _ => cq⟩
      have h := rows.cut {v} (singleton_subset_iff.mpr vs) (singleClique v)
      simp [not_nonempty_iff_eq_empty.mp z] at h
      exact ⟨∅,by simp [h]⟩
    exact ⟨∅,by simp [vs]⟩
  choose P prop using aux
  refine ⟨P,⟨fun v vs => (prop v).1 vs,?_⟩,fun v => (prop v).2.1⟩
  intro u _ v _ uv
  apply disjoint_left.mpr
  intro c cu cv
  obtain ⟨p,hp,e,a⟩ := (prop u).2.2 c cu
  obtain ⟨q,hq,k,z⟩ := (prop v).2.2 c cv
  obtain rfl := st.good.2.2 p hp q hq u v uv c a z
  exact uv.ne (by simpa using e.symm.trans k)

theorem pool (rows : Rows G b L s) (free : Free G)
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < s.card →
      Free H → ∀ d, Bound H d) :
    ∃ P, Multi G s (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ square (L v) := by
  obtain ⟨F,st⟩ := start_rows rows
  generalize en : (pending s F).card = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n rec =>
    by_cases last : ∀ p ∈ F, p.node.card ≤ 1
    · exact finish rows st last
    push Not at last
    obtain ⟨q,hq,l⟩ := last
    obtain ⟨p,hp,mx⟩ := exists_max_image F (fun t => t.node.card) ⟨q,hq⟩
    have sz : 1 < p.node.card := l.trans_le (mx q hq)
    obtain ⟨B,num,bs,src⟩ := supply st hp mx
    have val := st.good.1 p hp
    obtain ⟨i,hi⟩ := val.2.2.1
    have d := st.live p hp i hi
    obtain ⟨fr,card⟩ := quotient_induced d.bi free
    have step := ih _ _ (card.trans_lt (rows.small i _ d sz)) fr (demand G b L p.node)
    obtain ⟨T,sp⟩ := split_node d.bi (Uniform.sub (rows.reg i) d.sub)
      (fun C cs => rows.cut C (cs.trans (val.sub (st.live p hp))))
      (val.2.2.1.mono val.2.2.2.1) bs num step
    obtain ⟨U,next,lt⟩ := advance rows st hp mx sz src sp
    exact rec _ ((card_lt_card lt).trans_eq en) U next rfl
end PFive
