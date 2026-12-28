module

public import PFive.Packets

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

theorem first_contains (d : Stop G H D) : ∃ A, First G H A ∧ D ⊆ A := by
  obtain ⟨u,hu⟩ := d.ne
  obtain ⟨A,a,ha⟩ := (first_partition G H).2.1 u (d.sub hu)
  exact ⟨A,a,(d.strong a.1.md a.1.sub hu ha).elim id (a.2 D d)⟩

/-- A second label shared across linked stops is common on both. -/
theorem forced (reg : Regular G L H) (d : Stop G H D) (a : Stop G H X)
    (ne : D ≠ X) (fd : First G H D) (fa : First G H X)
    {u v : V} (hu : u ∈ D) (hv : v ∈ X) (uv : G.Adj u v)
    {j : J} (ju : j ∈ L u) (jv : j ∈ L v) : j ∈ common L D :=
  shared reg d.md d.sub d.bi.2 hu (a.sub hv)
    (fun h => ne ((first_partition G H).2.2 D fd X fa v h hv)) uv ju jv

structure Batch (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (H : Finset V) (R : Finset J) (f : Finset V → Finset (J × J)) : Prop where
  valid : ∀ D, First G H D → Valid G b L ⟨D,R,f D⟩
  separate : ∀ D, First G H D → ∀ X, First G H X → D ≠ X → Link G D X →
    Disjoint (f D) (f X)

theorem Batch.unique {f : Finset V → Finset (J × J)} (a : Batch G b L H R f)
    (reg : Regular G L H) (d : First G H D) (x : First G H X)
    {u v : V} (uv : G.Adj u v) {c : J × J}
    (p : Allowed L ⟨D,R,f D⟩ u c) (q : Allowed L ⟨X,R,f X⟩ v c) : D = X := by
  by_contra ne
  exact disjoint_left.mp (a.separate D d X x ne ⟨u,p.1,v,q.1,uv⟩)
    (p.2.2.2 (forced reg d.1 x.1 ne d x p.1 q.1 uv p.2.2.1 q.2.2.1))
    (q.2.2.2 (forced reg x.1 d.1 (Ne.symm ne) x d q.1 p.1 uv.symm q.2.2.1 p.2.2.1))

theorem deliver (reg : Regular G L H) (rn : R.Nonempty) (rs : R ⊆ common L H)
    {B : Finset (J × J)} (bs : B ⊆ square R)
    (num : B.card = deficit G b L H R ^ 2) (le : deficit G b L H R ≤ R.card) :
    ∃ f, Batch G b L H R f ∧ ∀ D, First G H D → ∀ c ∈ f D, c.2 ∈ R → c ∈ B := by
  obtain ⟨M,mr,mc⟩ := exists_subset_card_eq le
  obtain ⟨T,ok⟩ := allocate H _ (trim_reg reg R M) (trim_cuts G b L H mr mc)
  obtain ⟨g,good,dis⟩ := rename_palette (square M) B (by rw [sq_card,mc,num])
  let A D := T D ∩ R
  let N D := T D \ R
  let P D := g (square (A D))
  let Q D := R ×ˢ N D
  let f D := P D ∪ Q D
  have sub D (d : First G H D) : T D ⊆ (common L D \ R) ∪ M := by
    rw [← trim_common L R M d.1.ne]
    exact (ok.1 D d).1
  have am D (d : First G H D) : A D ⊆ M := by
    intro i hi
    obtain ⟨it,ir⟩ := mem_inter.mp hi
    exact (mem_union.mp (sub D d it)).resolve_left fun h => (mem_sdiff.mp h).2 ir
  have ns D (d : First G H D) : N D ⊆ common L D \ R := by
    intro i hi
    obtain ⟨it,ir⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (sub D d it)).resolve_right fun h => ir (mr h)
  have info D (d : First G H D) := good (square (A D)) (product_subset_product (am D d) (am D d))
  have ps D (d : First G H D) : P D ⊆ square R := (info D d).1.trans bs
  have no D c (h : c ∈ Q D) : c.2 ∉ R := (mem_sdiff.mp (mem_product.mp h).2).2
  have sep D (d : First G H D) X : Disjoint (P D) (Q X) :=
    disjoint_left.mpr fun c h k => no X c k (mem_product.mp (ps D d h)).2
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro D d
    have rd := rs.trans (common_sub d.1.ne d.1.sub)
    refine ⟨d.1.ne,d.1.bi,rn,rd,union_subset
      ((ps D d).trans (product_subset_product (Subset.refl _) rd))
      (product_subset_product (Subset.refl _) ((ns D d).trans sdiff_subset)),?_⟩
    change R.card * residual G b L D ^ 2 ≤ (common L D).card * (P D ∪ Q D).card
    have count : (A D).card + (N D).card = residual G b L D :=
      (card_inter_add_card_sdiff (T D) R).trans
        (((ok.1 D d).2).trans (trim_residual G b L d.1.ne rd mr))
    have room := card_le_card (ns D d)
    rw [card_sdiff_of_subset rd] at room
    have pc : (P D).card = (A D).card ^ 2 := (info D d).2.trans (sq_card _)
    rw [card_union_of_disjoint (sep D d D),pc,show (Q D).card = R.card * (N D).card from card_product _ _,
      show (N D).card = residual G b L D - (A D).card by omega]
    exact budget _ _ _ _ (by omega) (card_le_card ((am D d).trans mr)) (card_le_card rd) (by omega)
  · intro D d X x ne link
    have h := ok.2 D d X x ne link
    have pp : Disjoint (P D) (P X) := dis _ _ (disjoint_left.mpr fun _ u v =>
      disjoint_left.mp h (mem_inter.mp (mem_product.mp u).1).1 (mem_inter.mp (mem_product.mp v).1).1)
    have qq : Disjoint (Q D) (Q X) := disjoint_left.mpr fun _ u v =>
      disjoint_left.mp h (mem_sdiff.mp (mem_product.mp u).2).1 (mem_sdiff.mp (mem_product.mp v).2).1
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pp,sep D d X⟩,
      disjoint_union_right.mpr ⟨(sep X x D).symm,qq⟩⟩
  intro D d c h k
  exact (info D d).1 ((mem_union.mp h).resolve_right fun z => no D c z k)

end PFive
