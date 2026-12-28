module

public import PFive.Delivery

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

structure Rows (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (s : Finset V) : Prop where
  cut : Cuts G b L s
  reg : ∀ i, Regular G L (Support L i s)
  transfer : ∀ i j D, Stop G (Support L i s) D → j ∈ common L D → Stop G (Support L j s) D
  small : ∀ i D, Stop G (Support L i s) D → 1 < D.card → D.card < s.card

theorem packets {I : Type} (U : Finset I) (H : I → Finset V) (R : I → Finset J)
    (f : I → Finset V → Finset (J × J)) (G : SimpleGraph V) :
    ∃ F : Finset (Packet V J), ∀ p, p ∈ F ↔
      ∃ i ∈ U, ∃ D, First G (H i) D ∧ p = ⟨D,R i,f i D⟩ := by
  refine ⟨U.biUnion fun i => ((H i).powerset.filter (First G (H i))).image
    (fun D => (⟨D,R i,f i D⟩ : Packet V J)),?_⟩
  intro p
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
    obtain ⟨D,hd,e⟩ := mem_image.mp hp
    exact ⟨i,hi,D,(mem_filter.mp hd).2,e.symm⟩
  rintro ⟨i,hi,D,d,rfl⟩
  exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨D,mem_filter.mpr ⟨mem_powerset.mpr d.1.sub,d⟩,rfl⟩⟩

theorem start_rows (h : Rows G b L s) : ∃ F, State G b L s F := by
  let H i := Support L i s
  have aux (i : J) : ∃ f, Batch G b L (H i) {i} f := by
    obtain ⟨T,ok⟩ := allocate (H i) L (h.reg i)
      (fun C cs => h.cut C (cs.trans (filter_subset _ _)))
    refine ⟨fun D => {i} ×ˢ T D,?_,?_⟩
    · intro D d
      obtain ⟨sub,num⟩ := ok.1 D d
      have le := num.symm.trans_le (card_le_card sub)
      have ic := mem_common (L := L) (j := i) d.1.ne fun _ hv => (mem_filter.mp (d.1.sub hv)).2
      refine ⟨d.1.ne,d.1.bi,singleton_nonempty _,singleton_subset_iff.mpr ic,
        product_subset_product (Subset.refl _) sub,?_⟩
      change ({i} : Finset J).card * residual G b L D ^ 2 ≤
        (common L D).card * ({i} ×ˢ T D).card
      rw [card_product,card_singleton,one_mul,one_mul,num,pow_two]
      exact Nat.mul_le_mul_right _ le
    intro D d X x ne link
    exact disjoint_left.mpr fun _ a b' => disjoint_left.mp (ok.2 D d X x ne link)
      (mem_product.mp a).2 (mem_product.mp b').2
  choose f ok using aux
  obtain ⟨F,mem⟩ := packets (s.biUnion L) H (fun i => {i}) f G
  have incl (i : J) (D) (d : First G (H i) D) : (⟨D,{i},f i D⟩ : Packet V J) ∈ F := by
    obtain ⟨u,hu⟩ := d.1.ne
    obtain ⟨us,iu⟩ := mem_filter.mp (d.1.sub hu)
    exact (mem _).mpr ⟨i,mem_biUnion.mpr ⟨u,us,iu⟩,D,d,rfl⟩
  refine ⟨F,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp hp
    exact (ok i).valid D d
  · intro p hp q hq
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp hp
    obtain ⟨j,_,X,x,rfl⟩ := (mem q).mp hq
    intro a ai aj u hu hv
    have e : i = j := (mem_singleton.mp ai).symm.trans (mem_singleton.mp aj)
    subst j
    rw [(first_partition G (H i)).2.2 D d X x u hu hv]
  · intro p hp q hq
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp hp
    obtain ⟨j,_,X,x,rfl⟩ := (mem q).mp hq
    intro u v uv c a z
    have e : i = j := (mem_singleton.mp a.2.1).symm.trans (mem_singleton.mp z.2.1)
    subst j
    rw [(ok i).unique (h.reg i) d x uv a z]
  · intro p hp
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp hp
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact d.1
  · intro u us i iu
    obtain ⟨D,d,hu⟩ := (first_partition G (H i)).2.1 u (mem_filter.mpr ⟨us,iu⟩)
    exact ⟨_,incl i D d,hu,mem_singleton_self _⟩
  intro p hp
  obtain ⟨i,_,X,x,rfl⟩ := (mem p).mp hp
  intro D d j hj
  obtain ⟨A,a,da⟩ := first_contains (h.transfer i j D (d.up x.1.sub x.1.md) hj)
  exact ⟨_,incl j A a,da,mem_singleton_self _⟩
end PFive
