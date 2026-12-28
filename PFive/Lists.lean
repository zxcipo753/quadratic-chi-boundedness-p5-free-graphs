module

public import PFive.Finish

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

def lists (G : SimpleGraph V) (Q : Finset V) (A : V → Finset J) (v : V) :=
  (Q.filter fun q => ¬ G.Adj q v).biUnion A

variable [Fintype V] {Q : Finset V} {A : V → Finset J}

theorem list_cut (cl : Clique G Q) (maxQ : ∑ q ∈ Q, b q = weight G univ b)
    (sizes : ∀ q ∈ Q, (A q).card = b q) (dis : Set.PairwiseDisjoint (Q : Set V) A) :
    Cuts G b (lists G Q A) univ := by
  intro C _ cc
  let Z := Q.filter fun q => ∀ v ∈ C, G.Adj q v
  have zq : Z ⊆ Q := filter_subset _ _
  have sep : Disjoint C Z := disjoint_left.mpr fun u hu hz =>
    ((mem_filter.mp hz).2 u hu).ne rfl
  have union : Clique G (C ∪ Z) := by
    intro u hu v hv ne
    rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with d|d
    · exact cc u a v d ne
    · exact ((mem_filter.mp d).2 u a).symm
    · exact (mem_filter.mp a).2 v d
    exact cl u (zq a) v (zq d) ne
  have le := (peak_spec G univ (fun S => ∑ v ∈ S, b v)).2 _ (subset_univ _) union
  change ∑ v ∈ C ∪ Z, b v ≤ weight G univ b at le
  rw [sum_union sep,← maxQ,← sum_sdiff zq] at le
  have sub : (Q \ Z).biUnion A ⊆ C.biUnion (lists G Q A) := by
    intro i hi
    obtain ⟨q,hq,iq⟩ := mem_biUnion.mp hi
    obtain ⟨qq,nz⟩ := mem_sdiff.mp hq
    have bad : ¬ ∀ v ∈ C, G.Adj q v := fun h => nz (mem_filter.mpr ⟨qq,h⟩)
    push Not at bad
    obtain ⟨v,vc,e⟩ := bad
    exact mem_biUnion.mpr ⟨v,vc,mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨qq,e⟩,iq⟩⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion (show Set.PairwiseDisjoint (↑(Q \ Z) : Set V) A from
    fun _ h _ k => dis (mem_sdiff.mp h).1 (mem_sdiff.mp k).1),
    sum_congr rfl (show ∀ q ∈ Q \ Z, (A q).card = b q from fun q h => sizes q (mem_sdiff.mp h).1)]
  exact Nat.le_of_add_le_add_right le

omit [Fintype V] in
theorem owner (dis : Set.PairwiseDisjoint (Q : Set V) A) {v : V} {i : J}
    (h : i ∈ lists G Q A v) : ∃ q ∈ Q, ∀ w, i ∈ lists G Q A w ↔ ¬ G.Adj q w := by
  obtain ⟨q,hq,iq⟩ := mem_biUnion.mp h
  have qq := (mem_filter.mp hq).1
  refine ⟨q,qq,fun w => ⟨?_,fun n => mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨qq,n⟩,iq⟩⟩⟩
  intro k
  obtain ⟨t,ht,it⟩ := mem_biUnion.mp k
  have e : q = t := by
    by_contra ne
    exact disjoint_left.mp (dis qq (mem_filter.mp ht).1 ne) iq it
  rw [e]
  exact (mem_filter.mp ht).2

theorem list_rows (free : Free G) (cl : Clique G Q) (maxQ : ∑ q ∈ Q, b q = weight G univ b)
    (sizes : ∀ q ∈ Q, (A q).card = b q) (dis : Set.PairwiseDisjoint (Q : Set V) A) :
    Rows G b (lists G Q A) univ := by
  let L := lists G Q A
  have own i v (h : i ∈ L v) : ∃ q ∈ Q, Support L i univ = row G univ q := by
    obtain ⟨q,hq,eq⟩ := owner dis h
    exact ⟨q,hq,by ext; simp [Support,row,L,eq]⟩
  refine ⟨list_cut cl maxQ sizes dis,?_,?_,?_⟩
  · intro i j x hx jx y hy jy xy z hz jz zx
    obtain ⟨q,hq,eq⟩ := own i x (mem_filter.mp hx).2
    obtain ⟨t,ht,et⟩ := owner dis jx
    rw [eq] at hx hy hz
    exact row_uniform free cl hq univ ⟨t,ht⟩ x hx ((et x).mp jx)
      y hy ((et y).mp jy) xy z hz (fun e => jz ((et z).mpr e)) zx
  · intro i j D d jd
    obtain ⟨v,hv⟩ := d.ne
    obtain ⟨q,hq,eq⟩ := own i v (mem_filter.mp (d.sub hv)).2
    obtain ⟨t,ht,et⟩ := own j v (common_mem jd hv)
    rw [eq] at d
    rw [et]
    refine row_transfer free cl hq ht d ?_
    rw [← et]
    exact fun w hw => mem_filter.mpr ⟨mem_univ _,common_mem jd hw⟩
  intro i D d sz
  obtain ⟨v,hv⟩ := d.ne
  obtain ⟨q,_,eq⟩ := own i v (mem_filter.mp (d.sub hv)).2
  rw [eq] at d
  apply card_lt_card
  refine ⟨subset_univ _,fun sub => ?_⟩
  have dq := sub (mem_univ q)
  have one := d.bi.1 {q} (singleton_subset_iff.mpr dq) (singleton_nonempty _) (by
    intro u hu w hw e
    obtain rfl := mem_singleton.mp hu
    exact ((mem_filter.mp (d.sub hw)).2 e).elim)
  exact sz.not_ge (by simpa using card_le_card one)
end PFive
