module

public import PFive.Start

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

def Bound (G : SimpleGraph V) [Fintype V] (b : V → ℕ) :=
  ∀ (K : Type) (B : Finset K), weight G univ b ^ 2 ≤ B.card →
    ∃ P, Multi G univ (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ B

structure Split (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (X : Finset V) (B : Finset (J × J)) (F : Finset (Packet V J)) : Prop where
  good : Family G b L F
  inside : ∀ p ∈ F, Stop G X p.node ∧ p.node ⊂ X ∧ p.rows = common L X
  trace : ∀ p ∈ F, ∀ u c, Allowed L p u c → c.2 ∈ common L X → c ∈ B
  contain : ∀ D, Stop G X D → D ⊂ X → ∃ p ∈ F, D ⊆ p.node

theorem split_node (bi : Bi G X) (reg : Regular G L X) (cut : Cuts G b L X)
    (rn : (common L X).Nonempty) {B : Finset (J × J)} (bs : B ⊆ square (common L X))
    (num : B.card = residual G b L X ^ 2)
    (ih : Bound (quotient G X) (demand G b L X)) :
    ∃ F, Split G b L X B F := by
  let R := common L X
  obtain ⟨same,bound⟩ := quotient_bound bi reg b
  obtain ⟨P,hp,ps⟩ := ih _ B (by rw [num]; exact Nat.pow_le_pow_left bound _)
  have info (i : kids G X) := kid_mem.mp i.property
  have aux (i : kids G X) := deliver (Uniform.sub reg (info i).1.1) rn
    (common_sub (info i).2.1 (info i).1.1) ((ps i).trans bs)
    (hp.1 i (mem_univ _)) (deficit_le cut (info i).1.1 R)
  choose f ok back using aux
  obtain ⟨F,mem⟩ := packets univ (fun i : kids G X => i.val) (fun _ => R) f G
  have old (i : kids G X) (D) (d : First G i.val D) (u c)
      (a : Allowed L ⟨D,R,f i D⟩ u c) (k : c.2 ∈ R) : c ∈ P i :=
    back i D d c (a.2.2.2 (common_sub d.1.ne (d.1.sub.trans (info i).1.1) k)) k
  refine ⟨F,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  · intro p h
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp h
    exact (ok i).valid D d
  · intro p h q k
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp h
    obtain ⟨j,_,A,a,rfl⟩ := (mem q).mp k
    intro _ _ _ u hu hv
    have e : i = j := Subtype.ext (max_unique bi (info i) (info j) (d.1.sub hu) (a.1.sub hv))
    subst j
    rw [(first_partition G i.val).2.2 D d A a u hu hv]
  · intro p h q k
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp h
    obtain ⟨j,_,A,a,rfl⟩ := (mem q).mp k
    intro u v uv c z w
    by_cases e : i = j
    · subst j
      rw [(ok i).unique (Uniform.sub reg (info i).1.1) d a uv z w]
    have edge : (quotient G X).Adj i j := ⟨e,u,d.1.sub z.1,v,a.1.sub w.1,uv⟩
    have hc := same i j edge u (d.1.sub z.1) v (a.1.sub w.1) c.2 z.2.2.1 w.2.2.1
    exact (disjoint_left.mp (hp.2 i (mem_univ _) j (mem_univ _) edge)
      (old i D d u c z hc) (old j A a v c w hc)).elim
  · intro p h
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp h
    have a := info i
    exact ⟨d.1.up a.1.1 a.2.2.1,⟨d.1.sub.trans a.1.1,fun k => a.1.2 (k.trans d.1.sub)⟩,rfl⟩
  · intro p h
    obtain ⟨i,_,D,d,rfl⟩ := (mem p).mp h
    exact fun u c z k => ps i (old i D d u c z k)
  intro D d lt
  obtain ⟨A,a,da⟩ := extend_module lt d.ne d.md
  let i : kids G X := ⟨A,kid_mem.mpr a⟩
  obtain ⟨Y,y,dy⟩ := first_contains (d.down da a.1.1)
  exact ⟨_,(mem _).mpr ⟨i,mem_univ _,Y,y,rfl⟩,dy⟩
end PFive
