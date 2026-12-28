module

public import PFive.Path

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive

variable {V L : Type} {G : SimpleGraph V} {s : Finset V}

def peak (G : SimpleGraph V) (s : Finset V) (f : Finset V → ℕ) :=
  (s.powerset.filter (Clique G)).sup f

theorem peak_spec (G : SimpleGraph V) (s : Finset V) (f : Finset V → ℕ) :
    (∃ C ⊆ s, Clique G C ∧ f C = peak G s f) ∧
    ∀ C ⊆ s, Clique G C → f C ≤ peak G s f := by
  let F := s.powerset.filter (Clique G)
  have emp : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),emptyClique⟩
  obtain ⟨C,hc,maxc⟩ := exists_max_image F f ⟨_,emp⟩
  exact ⟨⟨C,mem_powerset.mp (mem_filter.mp hc).1,(mem_filter.mp hc).2,
    le_antisymm (le_sup hc) (Finset.sup_le maxc)⟩,
    fun D ds cd => le_sup (mem_filter.mpr ⟨mem_powerset.mpr ds,cd⟩)⟩

def weight (G : SimpleGraph V) (s : Finset V) (b : V → ℕ) :=
  peak G s (fun C => ∑ v ∈ C, b v)

def Proper (G : SimpleGraph V) (f : V → L) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

def Multi (G : SimpleGraph V) (s : Finset V) (d : V → ℕ) (P : V → Finset L) : Prop :=
  (∀ v ∈ s, (P v).card = d v) ∧
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (P u) (P v)

variable [Fintype V]

def omega (G : SimpleGraph V) := peak G univ Finset.card

theorem unit_weight (G : SimpleGraph V) :
    weight G univ (fun _ => 1) = omega G := by simp [omega,weight]

theorem colorable (G : SimpleGraph V) : ∃ n : ℕ, ∃ f : V → Fin n, Proper G f :=
  ⟨_,Fintype.equivFin V, fun _ _ e h => e.ne ((Fintype.equivFin V).injective h)⟩

def chi (G : SimpleGraph V) := Nat.find (colorable G)

theorem optimal (G : SimpleGraph V) : ∃ f : V → Fin (chi G), Proper G f :=
  Nat.find_spec (colorable G)

def multiChi (G : SimpleGraph V) (d : V → ℕ) :=
  sInf {n : ℕ | ∃ P : V → Finset (Fin n), Multi G univ d P}

theorem multi_le {d : V → ℕ} {P : V → Finset L} (hp : Multi G univ d P)
    (B : Finset L) (sub : ∀ v, P v ⊆ B) :
    multiChi G d ≤ B.card := by
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
  let T (v : V) := B.attach.filter fun a => a.val ∈ P v
  have eq (v) : (T v).image Subtype.val = P v := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hb).2
    intro ha
    exact mem_image.mpr ⟨⟨a,sub v ha⟩,mem_filter.mpr ⟨mem_attach _ _,ha⟩,rfl⟩
  apply Nat.sInf_le
  refine ⟨fun v => (T v).image e,fun v hv => ?_,fun u hu v hv uv => ?_⟩
  · rw [card_image_of_injective _ e.injective,
      ← card_image_of_injective (T v) Subtype.val_injective,eq,hp.1 v hv]
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,bu,rfl⟩ := mem_image.mp ha
  obtain ⟨c,cv,ec⟩ := mem_image.mp hb
  obtain rfl := e.injective ec
  exact disjoint_left.mp (hp.2 u hu v hv uv) (mem_filter.mp bu).2 (mem_filter.mp cv).2

theorem ordinary_le {B : Finset L} {P : V → Finset L}
    (hp : Multi G univ (fun _ => 1) P) (sub : ∀ v, P v ⊆ B) :
    chi G ≤ B.card := by
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
  choose f hf using fun v => card_eq_one.mp (hp.1 v (mem_univ v))
  have mem (v) : f v ∈ P v := by rw [hf]; simp
  let g (v : V) : B := ⟨f v,sub v (mem v)⟩
  apply Nat.find_min' (colorable G)
  refine ⟨fun v => e (g v),fun u v uv eq => ?_⟩
  have same : f u = f v := congrArg Subtype.val (e.injective eq)
  exact disjoint_left.mp (hp.2 u (mem_univ _) v (mem_univ _) uv) (mem u) (same.symm ▸ mem v)

/-- Lemma 5.1, with the full nonnegative remainder. -/
theorem budget_identity (s a r x : ℕ) (xr : x ≤ r) (xa : x ≤ a)
    (room : a + (r - x) ≤ s) :
    s * (x^2 + a*(r-x)) =
      a*r^2 + x^2*(s-a-(r-x)) + (a-x)^2*(r-x) + a*(r-x)*(s-a-(r-x)) := by
  let u := r-x
  let v := a-x
  let w := s-a-u
  change s * (x^2 + a*u) = a*r^2 + x^2*w + v^2*u + a*u*w
  have er : r = x + u := by unfold u; omega
  have ea : a = x + v := by unfold v; omega
  have es : s = a + u + w := by unfold w u; omega
  rw [es,er,ea]
  ring

theorem budget (s a r x : ℕ) (xr : x ≤ r) (xa : x ≤ a) (as' : a ≤ s)
    (room : r-x ≤ s-a) : a*r^2 ≤ s * (x^2 + a*(r-x)) := by
  rw [budget_identity s a r x xr xa (by omega)]
  omega

end PFive
