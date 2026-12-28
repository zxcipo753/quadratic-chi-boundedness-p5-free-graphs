module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace PFive
noncomputable section
open Finset
open scoped Classical
variable {V J : Type} (G : SimpleGraph V)
/-- A finite set whose distinct vertices are pairwise adjacent. -/
def Clique (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y
/-- A finite set with no internal edge. -/
def Stable (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y
/-- Each vertex of s outside m sees all or none of m. Containment is separate. -/
def ModuleOn (s m : Finset V) : Prop :=
  ∀ z ∈ s, z ∉ m → ∀ x ∈ m, ∀ y ∈ m, G.Adj z x → G.Adj z y
/-- Outside each support, adjacency is constant along every edge in that support within s. -/
def Uniform (s : Finset V) (A : V → J → Prop) : Prop :=
  ∀ j x, x ∈ s → A x j → ∀ y, y ∈ s → A y j → G.Adj x y →
    ∀ z, z ∈ s → ¬ A z j → G.Adj z x → G.Adj z y
/-- Reachability from a by zero or more edges with both endpoints in s. -/
def Component (s : Finset V) (a : V) (x : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ s ∧ v ∈ s ∧ G.Adj u v) a x
/-- The vertices of s reachable from a, giving its component when a belongs to s. -/
def part (s : Finset V) (a : V) := s.filter (Component G s a)

variable {G} {s m C : Finset V} {A : V → J → Prop}
/-- No sequence of four consecutive edges with all six chords absent. Theorem `free_iff`
identifies this with excluding an induced path on five distinct vertices. -/
def Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj a e → ¬ G.Adj b d →
    ¬ G.Adj b e → ¬ G.Adj c e → False
/-- Nonneighbors of owner i in s, including i itself if present. -/
def row (G : SimpleGraph V) (s : Finset V) (i : V) :=
  s.filter fun x => ¬ G.Adj i x

/-- Lemma 2.1. An intersection component is a module in the first row. Swap owners for the second. -/
theorem row_modules (h : Free G) (q : Clique G C) {i j : V} (hi : i ∈ C) (hj : j ∈ C)
    (s : Finset V) (a : V) (ha : a ∈ row G s i) (ja : ¬ G.Adj j a) :
    ModuleOn G (row G s i) (part G (row G (row G s i) j) a) := by sorry
end
/-- The edge and nonedge requirements force all five vertices to be distinct. -/
theorem free_iff {V : Type} (G : SimpleGraph V) :
    Free G ↔ ¬ ∃ a b c d e, [a,b,c,d,e].Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
      ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e := by sorry

noncomputable section
open Finset
open scoped Classical

section
variable {V L : Type} {G : SimpleGraph V} {s : Finset V}
/-- Maximum of f on all cliques contained in s, including the empty clique. -/
def peak (G : SimpleGraph V) (s : Finset V) (f : Finset V → ℕ) :=
  (s.powerset.filter (Clique G)).sup f
/-- Maximum sum of natural vertex weights on a clique in s. -/
def weight (G : SimpleGraph V) (s : Finset V) (b : V → ℕ) :=
  peak G s (fun C => ∑ v ∈ C, b v)
/-- A coloring with different values at adjacent vertices. -/
def Proper (G : SimpleGraph V) (f : V → L) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v
/-- Exact demands on s, with disjoint color sets at adjacent vertices of s. -/
def Multi (G : SimpleGraph V) (s : Finset V) (d : V → ℕ) (P : V → Finset L) : Prop :=
  (∀ v ∈ s, (P v).card = d v) ∧
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (P u) (P v)

variable [Fintype V]
/-- Clique number of the whole graph, zero on an empty vertex type. -/
def omega (G : SimpleGraph V) := peak G univ Finset.card
/-- Distinct colors for distinct vertices witness a finite palette. -/
theorem colorable (G : SimpleGraph V) : ∃ n : ℕ, ∃ f : V → Fin n, Proper G f :=
  ⟨_,Fintype.equivFin V, fun _ _ e h => e.ne ((Fintype.equivFin V).injective h)⟩
/-- Least n admitting a proper coloring by Fin n. The empty graph needs no colors. -/
def chi (G : SimpleGraph V) := Nat.find (colorable G)
/-- Infimum of natural palette sizes for exact multicolorings. Finite demands
are feasible by giving vertices disjoint blocks, so this is a minimum. -/
def multiChi (G : SimpleGraph V) (d : V → ℕ) :=
  sInf {n : ℕ | ∃ P : V → Finset (Fin n), Multi G univ d P}

end

section
variable {V J : Type} {G : SimpleGraph V}
/-- All ordered pairs of labels in A, including diagonal pairs. -/
def square (A : Finset J) := A ×ˢ A
/-- The set Sᵥ of labels owned by nonneighbors of v in Q. Values of A off Q are ignored. -/
def lists (G : SimpleGraph V) (Q : Finset V) (A : V → Finset J) (v : V) :=
  (Q.filter fun q => ¬ G.Adj q v).biUnion A
/-- Every common palette of size at least the squared maximum clique weight suffices for b². -/
def Bound (G : SimpleGraph V) [Fintype V] (b : V → ℕ) :=
  ∀ (K : Type) (B : Finset K), weight G univ b ^ 2 ≤ B.card →
    ∃ P, Multi G univ (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ B

variable [Fintype V]
/-- Theorem 1.1. For any maximum-weight clique and disjoint labeling of the
prescribed sizes, assign bᵥ² pairs from each clique-derived table Sᵥ × Sᵥ, disjoint
on edges. Arbitrary vertex lists are outside the claim. -/
theorem integral (free : Free G) (b : V → ℕ) (Q : Finset V) (cl : Clique G Q)
    (mx : ∑ q ∈ Q, b q = weight G univ b) (A : V → Finset J)
    (sizes : ∀ q ∈ Q, (A q).card = b q) (dis : Set.PairwiseDisjoint (Q : Set V) A) :
    (∃ P, Multi G univ (fun v => b v ^ 2) P ∧ ∀ v, P v ⊆ square (lists G Q A v)) ∧
    multiChi G (fun v => b v ^ 2) ≤ weight G univ b ^ 2 := by sorry

/-- The square demands can be met on any single palette of sufficient size. -/
theorem weighted (free : Free G) (b : V → ℕ) : Bound G b := by sorry

/-- Corollary 1.2. Every finite P₅-free graph satisfies χ(G) ≤ ω(G)². -/
theorem quadratic (free : Free G) : chi G ≤ omega G ^ 2 := by sorry

end

section
variable {V : Type} {G : SimpleGraph V} {s A B D X : Finset V} {a b : V}
/-- Every nonempty subset closed under neighbors in s fills s. This holds vacuously for empty s. -/
def Conn (G : SimpleGraph V) (s : Finset V) :=
  ∀ A ⊆ s, A.Nonempty → (∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A) → s ⊆ A
/-- Connectivity on s in both the graph and its complement. -/
def Bi (G : SimpleGraph V) (s : Finset V) := Conn G s ∧ Conn Gᶜ s
/-- A stop is a nonempty module connected in both the graph and its complement. -/
structure Stop (G : SimpleGraph V) (s A : Finset V) : Prop where
  sub : A ⊆ s
  ne : A.Nonempty
  md : ModuleOn G s A
  bi : Bi G A
/-- An inclusion-maximal proper nonempty module of s. -/
def MaxChild (G : SimpleGraph V) (s A : Finset V) :=
  A ⊂ s ∧ A.Nonempty ∧ ModuleOn G s A ∧
  ∀ B, B ⊂ s → ModuleOn G s B → A ⊆ B → B ⊆ A
/-- A nonempty connected subset of s closed under neighbors in s. -/
def Comp (G : SimpleGraph V) (s A : Finset V) :=
  A ⊆ s ∧ A.Nonempty ∧ Conn G A ∧ ∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A
/-- Use components at a union, complement components at a join, else maximal proper modules. -/
def Child (G : SimpleGraph V) (s A : Finset V) :=
  if ¬ Conn G s then Comp G s A else
  if ¬ Conn Gᶜ s then Comp Gᶜ s A else MaxChild G s A
/-- The nonempty parts selected by F cover s and distinct parts are disjoint. -/
def Partition (s : Finset V) (F : Finset V → Prop) :=
  (∀ A, F A → A ⊆ s ∧ A.Nonempty) ∧
  (∀ a ∈ s, ∃ A, F A ∧ a ∈ A) ∧
  ∀ A, F A → ∀ B, F B → ∀ a ∈ A, a ∈ B → A = B

/-- Lemma 2.2. Children partition a nonsingleton into modules, with containment at prime
steps and whole children in every module that straddles a union or join. -/
theorem tree (G : SimpleGraph V) (sz : 1 < s.card) :
    Partition s (Child G s) ∧
    (∀ A, Child G s A → A ⊂ s ∧ ModuleOn G s A) ∧
    (Bi G s → ∀ B, B ⊂ s → B.Nonempty → ModuleOn G s B → ∃ A, Child G s A ∧ B ⊆ A) ∧
    (¬ Bi G s → ∀ B ⊆ s, ModuleOn G s B → ∀ A, Child G s A →
      ∀ a ∈ A, a ∈ B → ¬ B ⊆ A → A ⊆ B) := by sorry

end

section
variable {V J : Type} {G : SimpleGraph V} {s A B D X Y : Finset V} {a : V}
/-- An inclusion-maximal stop in s, possibly s itself. -/
def First (G : SimpleGraph V) (s D : Finset V) :=
  Stop G s D ∧ ∀ X, Stop G s X → D ⊆ X → X ⊆ D
/-- X is the nearest stop strictly containing D in s, with no stop strictly between them. -/
def PredStop (G : SimpleGraph V) (s X D : Finset V) :=
  Stop G s X ∧ Stop G s D ∧ D ⊂ X ∧
    ∀ Y, Stop G s Y → D ⊂ Y → Y ⊂ X → False

/-- Lemma 2.1 under restriction to an arbitrary subset of the first row. -/
theorem row_restriction (h : Free G) (q : Clique G X) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (hs : A ⊆ row G s i) (ha : a ∈ A) (ja : ¬ G.Adj j a) :
    ModuleOn G A (part G (row G A j) a) := by sorry

/-- Lemma 2.3. A stop transfers exactly to rows containing it, and a predecessor
relation transfers exactly to rows containing the predecessor. -/
theorem sync {i j : V} (h : Free G) (q : Clique G A) (hi : i ∈ A) (hj : j ∈ A) :
    (Stop G (row G s i) D → (Stop G (row G s j) D ↔ D ⊆ row G s j)) ∧
    (PredStop G (row G s i) X D →
      (PredStop G (row G s j) X D ↔ X ⊆ row G s j)) := by sorry

end

section
variable {V J : Type} {G : SimpleGraph V} {s A B D X : Finset V}
  {b : V → ℕ} {L : V → Finset J}
/-- Labels present at every vertex of a nonempty D. The value for empty D is empty. -/
def common (L : V → Finset J) (D : Finset V) :=
  (D.biUnion L).filter fun j => ∀ v ∈ D, j ∈ L v
/-- Maximum clique weight after subtracting the number of labels meeting the clique
outside R. Truncation at zero preserves the maximum since the empty clique contributes zero. -/
def deficit (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J)
    (D : Finset V) (R : Finset J) :=
  peak G D fun C => (∑ v ∈ C, b v) - (C.biUnion L \ R).card
/-- Deficit when the reserved labels are exactly those common to D. -/
def residual (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (D : Finset V) :=
  deficit G b L D (common L D)
/-- Every clique in s meets at least its weight in distinct tokens. -/
def Cuts (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (s : Finset V) :=
  ∀ C ⊆ s, Clique G C → ∑ v ∈ C, b v ≤ (C.biUnion L).card
/-- Each component of each label support is a module in s, expressed edge by edge. -/
def Regular (G : SimpleGraph V) (L : V → Finset J) (s : Finset V) :=
  Uniform G s (fun v j => j ∈ L v)
/-- Some edge joins A to B. For disjoint modules this forces all cross edges. -/
def Link (G : SimpleGraph V) (A B : Finset V) :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v
/-- Reversing an edge witnesses the reverse link. -/
theorem Link.symm (h : Link G A B) : Link G B A := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨v,hv,u,hu,e.symm⟩
/-- Covering tokens in exact residual counts, disjoint on distinct linked first stops. -/
def Alloc (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (s : Finset V)
    (T : Finset V → Finset J) :=
  (∀ D, First G s D → T D ⊆ common L D ∧ (T D).card = residual G b L D) ∧
  ∀ A, First G s A → ∀ B, First G s B → A ≠ B → Link G A B → Disjoint (T A) (T B)

/-- Lemma 3.1. The support component and clique conditions suffice for such an allocation. -/
theorem tokens (s : Finset V) (L : V → Finset J)
    (modules : ∀ j a, a ∈ s → j ∈ L a → ModuleOn G s (part G (s.filter fun v => j ∈ L v) a))
    (cut : Cuts G b L s) : ∃ T, Alloc G b L s T := by sorry

/-- All maximal proper nonempty modules of X, the children at a prime step. -/
def kids (G : SimpleGraph V) (X : Finset V) := X.powerset.filter (MaxChild G X)
/-- Graph on these modules, with an edge between distinct linked modules. -/
def quotient (G : SimpleGraph V) (X : Finset V) : SimpleGraph (kids G X) where
  Adj i j := i ≠ j ∧ Link G i.val j.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
/-- Child deficit relative to the labels common to the parent, before squaring. -/
def demand (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (X : Finset V)
    (i : kids G X) := deficit G b L i.val (common L X)

/-- Lemma 4.1. Adjacent children share only labels common to X. The quotient
clique weight for the child deficits is at most the residual of X. -/
theorem quotient_bound (bi : Bi G X) (reg : Regular G L X) (b : V → ℕ) :
    (∀ i j, (quotient G X).Adj i j → ∀ u ∈ i.val, ∀ v ∈ j.val,
      ∀ t ∈ L u, t ∈ L v → t ∈ common L X) ∧
    weight (quotient G X) univ (demand G b L X) ≤ residual G b L X := by sorry

end

/-- Lemma 5.1. A group of `a` rows has at least its proportional share when s > 0. -/
theorem budget (s a r x : ℕ) (xr : x ≤ r) (xa : x ≤ a) (as' : a ≤ s)
    (room : r-x ≤ s-a) : a*r^2 ≤ s * (x^2 + a*(r-x)) := by sorry

/-- The exact budget identity with three nonnegative remainder terms. -/
theorem budget_identity (s a r x : ℕ) (xr : x ≤ r) (xa : x ≤ a)
    (room : a + (r - x) ≤ s) :
    s * (x^2 + a*(r-x)) =
      a*r^2 + x^2*(s-a-(r-x)) + (a-x)^2*(r-x) + a*(r-x)*(s-a-(r-x)) := by sorry

/-- Lemma A.2 assumes this finite-additivity interface for events observable from
groups of variables. It requires normalization, nonnegativity, closure under differences,
monotone observability and independence across disjoint groups. Lemma A.3 proves the
needed facts separately for its finite Bernoulli product. -/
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
/-- Outcomes avoiding every event indexed by S. -/
def avoiding (A : I → Set Ω) (S : Finset I) : Set Ω := {w | ∀ i ∈ S, w ∉ A i}

/-- Lemma A.2. In an `Experiment`, the product bound over other events with intersecting
supports gives positive avoidance probability. Only the family F needs to be finite. -/
theorem avoidance (P : Experiment Ω J) (F : Finset I) (U : I → Set J)
    (A : I → Set Ω) (x : I → ℝ)
    (obs : ∀ i ∈ F, P.observable (U i) (A i))
    (hx : ∀ i ∈ F, 0 ≤ x i ∧ x i < 1)
    (criterion : ∀ i ∈ F, P.prob (A i) ≤
      x i * ∏ j ∈ F.filter (fun j => j ≠ i ∧ ¬ Disjoint (U i) (U j)), (1 - x j)) :
    0 < P.prob (avoiding A F) := by sorry
open Real
/-- Lemma A.3. A triangle-free graph on (2ᵏ)² vertices with every stable set
smaller than 256 k 2ᵏ exists for k ≥ 12. No probability model is assumed. -/
theorem ramsey (k : ℕ) (hk : 12 ≤ k) :
    ∃ T : SimpleGraph (Fin ((2 ^ k)^2)),
      (∀ S, Clique T S → S.card ≤ 2) ∧ (∀ S, Stable T S → S.card < 256 * k * 2 ^ k) := by sorry
/-- Proposition A.1. For every real d < 2, even negative, and every K > 0, some
nonempty finite P₅-free graph has χ > Kωᵈ. No probability model or Ramsey bound is assumed. -/
theorem sharp (d K : ℝ) (hd' : d < 2) (hkpos : 0 < K) :
    ∃ (W : Type) (_inst : Fintype W) (H : SimpleGraph W),
      1 ≤ Fintype.card W ∧ Free H ∧ K * (omega H : ℝ) ^ d < chi H := by sorry
end
end PFive
