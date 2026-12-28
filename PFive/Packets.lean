module

public import PFive.Quotient

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive

variable {V J K : Type} {G : SimpleGraph V} {s D X : Finset V} {L : V → Finset J}
  {b : V → ℕ}

def square (A : Finset J) := A ×ˢ A

theorem sq_card (A : Finset J) : (square A).card = A.card ^ 2 := by
  rw [square,card_product,pow_two]

/-- A common injective renaming of all subsets of a finite palette. -/
theorem rename_palette (A : Finset J) (B : Finset K) (le : A.card ≤ B.card) :
    ∃ f : Finset J → Finset K, (∀ D ⊆ A, f D ⊆ B ∧ (f D).card = D.card) ∧
    ∀ D E, Disjoint D E → Disjoint (f D) (f E) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card B by simpa using le)
  let g (i : A) := (e i).val
  have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  let T (D : Finset J) := A.attach.filter fun i => i.val ∈ D
  refine ⟨fun D => (T D).image g,?_,?_⟩
  · intro D ds
    constructor
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (e i).property
    have eq : (T D).image Subtype.val = D := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp hi).2
      intro hj
      exact mem_image.mpr ⟨⟨j,ds hj⟩,mem_filter.mpr ⟨mem_attach _ _,hj⟩,rfl⟩
    rw [card_image_of_injective _ inj,← card_image_of_injective (T D) Subtype.val_injective,eq]
  intro D E dis
  apply disjoint_left.mpr
  intro j h k
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨l,hl,eq⟩ := mem_image.mp k
  obtain rfl := inj eq
  exact disjoint_left.mp dis (mem_filter.mp hi).2 (mem_filter.mp hl).2

structure Packet (V J : Type) where
  node : Finset V
  rows : Finset J
  colors : Finset (J × J)

def Allowed (L : V → Finset J) (p : Packet V J) (v : V) (c : J × J) :=
  v ∈ p.node ∧ c.1 ∈ p.rows ∧ c.2 ∈ L v ∧ (c.2 ∈ common L p.node → c ∈ p.colors)

def Valid (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (p : Packet V J) :=
  p.node.Nonempty ∧ Bi G p.node ∧ p.rows.Nonempty ∧ p.rows ⊆ common L p.node ∧
  p.colors ⊆ p.rows ×ˢ common L p.node ∧
  p.rows.card * residual G b L p.node ^ 2 ≤ (common L p.node).card * p.colors.card

def Family (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (F : Finset (Packet V J)) :=
  (∀ p ∈ F, Valid G b L p) ∧
  (∀ p ∈ F, ∀ q ∈ F, ∀ i ∈ p.rows, i ∈ q.rows → ∀ u ∈ p.node, u ∈ q.node → p = q) ∧
  ∀ p ∈ F, ∀ q ∈ F, ∀ u v, G.Adj u v → ∀ c, Allowed L p u c → Allowed L q v c → p = q

def Support (L : V → Finset J) (i : J) (s : Finset V) := s.filter fun v => i ∈ L v

def Live (G : SimpleGraph V) (L : V → Finset J) (s : Finset V) (p : Packet V J) :=
  ∀ i ∈ p.rows, Stop G (Support L i s) p.node

/-- Every active stop is contained in the current stop of every
row on which it occurs. -/
structure State (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (s : Finset V) (F : Finset (Packet V J)) : Prop where
  good : Family G b L F
  live : ∀ p ∈ F, Live G L s p
  cover : ∀ u ∈ s, ∀ i ∈ L u, ∃ p ∈ F, u ∈ p.node ∧ i ∈ p.rows
  sync : ∀ p ∈ F, ∀ D, Stop G p.node D → ∀ i ∈ common L D,
    ∃ q ∈ F, D ⊆ q.node ∧ i ∈ q.rows

theorem Valid.sub {p : Packet V J} (h : Valid G b L p) (l : Live G L s p) : p.node ⊆ s :=
  (l _ h.2.2.1.choose_spec).sub.trans (filter_subset _ _)

theorem Valid.color {p : Packet V J} (h : Valid G b L p) {c} (hc : c ∈ p.colors) :
    c.1 ∈ p.rows ∧ c.2 ∈ common L p.node := mem_product.mp (h.2.2.2.2.1 hc)

theorem supply {F : Finset (Packet V J)} (st : State G b L s F)
    {p : Packet V J} (hp : p ∈ F) (mx : ∀ q ∈ F, q.node.card ≤ p.node.card) :
    ∃ B : Finset (J × J), B.card = residual G b L p.node ^ 2 ∧
      B ⊆ square (common L p.node) ∧
      ∀ c ∈ B, ∃ q ∈ F, q.node = p.node ∧ c ∈ q.colors := by
  let T := F.filter fun q => q.node = p.node
  let R := common L p.node
  have valid (q) (hq : q ∈ T) := st.good.1 q (mem_filter.mp hq).1
  have eq (q) (hq : q ∈ T) := (mem_filter.mp hq).2
  have rs (q) (hq : q ∈ T) : q.rows ⊆ R := by
    unfold R; rw [← eq q hq]; exact (valid q hq).2.2.2.1
  have all : T.biUnion Packet.rows = R := by
    ext i
    constructor
    · intro hi
      obtain ⟨q,hq,iq⟩ := mem_biUnion.mp hi
      exact rs q hq iq
    intro hi
    obtain ⟨q,hq,sub,iq⟩ := st.sync p hp p.node ⟨Subset.refl _,(st.good.1 p hp).1,module_self _ _,
      (st.good.1 p hp).2.1⟩ i hi
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,(eq_of_subset_of_card_le sub (mx q hq)).symm⟩,iq⟩
  have dis : Set.PairwiseDisjoint (T : Set (Packet V J)) Packet.colors := by
    intro q hq t ht ne
    apply disjoint_left.mpr
    intro c cq ct
    obtain ⟨u,hu⟩ := (valid q hq).1
    exact ne (st.good.2.1 q (mem_filter.mp hq).1 t (mem_filter.mp ht).1 c.1
      ((valid q hq).color cq).1 ((valid t ht).color ct).1 u hu
      (by rw [eq t ht,← eq q hq]; exact hu))
  have count : R.card * residual G b L p.node ^ 2 ≤ R.card * (T.biUnion Packet.colors).card := by
    have le : R.card ≤ ∑ q ∈ T, q.rows.card := by rw [← all]; exact card_biUnion_le
    refine (Nat.mul_le_mul_right _ le).trans ?_
    rw [card_biUnion dis,sum_mul,mul_sum]
    apply sum_le_sum
    intro q hq
    unfold R
    rw [← eq q hq]
    exact (valid q hq).2.2.2.2.2
  have h := st.good.1 p hp
  have pos : 0 < R.card := card_pos.mpr (h.2.2.1.mono h.2.2.2.1)
  obtain ⟨B,sub,num⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left count pos)
  have get (c) (hc : c ∈ B) := mem_biUnion.mp (sub hc)
  refine ⟨B,num,?_,?_⟩
  · intro c hc
    obtain ⟨q,hq,cq⟩ := get c hc
    obtain ⟨a,d⟩ := (valid q hq).color cq
    exact mem_product.mpr ⟨rs q hq a,by rw [← eq q hq]; exact d⟩
  intro c hc
  obtain ⟨q,hq,cq⟩ := get c hc
  exact ⟨q,(mem_filter.mp hq).1,eq q hq,cq⟩
end PFive
