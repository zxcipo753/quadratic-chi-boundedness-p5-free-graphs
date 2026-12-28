module

public import PFive.Tokens

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {X D : Finset V} {L : V → Finset J}

def kids (G : SimpleGraph V) (X : Finset V) := X.powerset.filter (MaxChild G X)

theorem kid_mem : D ∈ kids G X ↔ MaxChild G X D :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h⟩⟩

theorem kid_part (bi : Bi G X) (sz : 1 < X.card) (x : V) (hx : x ∈ X) :
    ∃ i : kids G X, x ∈ i.val := by
  have h := (tree G sz).1
  rw [prime_children bi] at h
  obtain ⟨A,ha,ax⟩ := h.2.1 x hx
  exact ⟨⟨A,kid_mem.mpr ha⟩,ax⟩

theorem kid_disjoint (bi : Bi G X) {i j : kids G X} (ne : i ≠ j) : Disjoint i.val j.val :=
  disjoint_left.mpr fun _ a b => ne (Subtype.ext
    (max_unique bi (kid_mem.mp i.property) (kid_mem.mp j.property) a b))

def quotient (G : SimpleGraph V) (X : Finset V) : SimpleGraph (kids G X) where
  Adj i j := i ≠ j ∧ Link G i.val j.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem joined (bi : Bi G X) {i j : kids G X} (e : (quotient G X).Adj i j) :
    ∀ u ∈ i.val, ∀ v ∈ j.val, G.Adj u v :=
  e.2.join (kid_mem.mp i.property).2.2.1 (kid_mem.mp j.property).2.2.1
    (kid_mem.mp i.property).1.1 (kid_mem.mp j.property).1.1 (kid_disjoint bi e.1)

theorem quotient_induced (bi : Bi G X) (h : Free G) :
    Free (quotient G X) ∧ Fintype.card (kids G X) ≤ X.card := by
  let f (i : kids G X) := (kid_mem.mp i.property).2.1.choose
  have mem (i) : f i ∈ i.val := (kid_mem.mp i.property).2.1.choose_spec
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (max_unique bi (kid_mem.mp i.property) (kid_mem.mp j.property)
      (mem i) (eq.symm ▸ mem j))
  have adj (i j) : (quotient G X).Adj i j ↔ G.Adj (f i) (f j) :=
    ⟨fun e => joined bi e _ (mem i) _ (mem j),fun e =>
      ⟨fun eq => e.ne (congrArg f eq),_,mem i,_,mem j,e⟩⟩
  constructor
  · intro a b c d e
    simp only [adj]
    exact h _ _ _ _ _
  have sub : univ.image f ⊆ X := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (kid_mem.mp i.property).1.1 (mem i)
  simpa only [card_image_of_injective _ inj,card_univ] using card_le_card sub

def demand (G : SimpleGraph V) (b : V → ℕ) (L : V → Finset J) (X : Finset V)
    (i : kids G X) := deficit G b L i.val (common L X)

/-- Lemma 4.1. The edge condition is stated directly on arbitrary
vertices of the two children. -/
theorem quotient_bound (bi : Bi G X) (reg : Regular G L X) (b : V → ℕ) :
    (∀ i j, (quotient G X).Adj i j → ∀ u ∈ i.val, ∀ v ∈ j.val,
      ∀ t ∈ L u, t ∈ L v → t ∈ common L X) ∧
    weight (quotient G X) univ (demand G b L X) ≤ residual G b L X := by
  constructor
  · intro i j e u hu v hv t tu tv
    have a := kid_mem.mp i.property
    have b' := kid_mem.mp j.property
    let S := X.filter fun x => t ∈ L x
    have us : u ∈ S := mem_filter.mpr ⟨a.1.1 hu,tu⟩
    let D := part G S u
    have ud : u ∈ D := root_mem us
    have vd : v ∈ D := part_step ud (mem_filter.mpr ⟨b'.1.1 hv,tv⟩) (joined bi e u hu v hv)
    have ds : D ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
    have dm : ModuleOn G X D := by
      convert components_iff.mp reg t u (a.1.1 hu) tu using 2
      ext
      simp [S]
    by_cases sub : X ⊆ D
    · exact mem_common ⟨u,a.1.1 hu⟩ fun _ hx => (mem_filter.mp (mem_filter.mp (sub hx)).1).2
    obtain ⟨A,ha,da⟩ := extend_module ⟨ds,sub⟩ ⟨u,ud⟩ dm
    exact (e.1 (Subtype.ext ((max_unique bi a ha hu (da ud)).trans
      (max_unique bi ha b' (da vd) hv)))).elim
  unfold weight peak
  apply Finset.sup_le
  intro K hk
  have cl := (mem_filter.mp hk).2
  have bound (C) (cs : C ⊆ X) (cc : Clique G C) :
      ∑ v ∈ C, b v ≤ residual G b L X + (C.biUnion L \ common L X).card := by
    have le : (∑ v ∈ C, b v) - (C.biUnion L \ common L X).card ≤ residual G b L X :=
      (peak_spec G X (fun E => (∑ v ∈ E, b v) - (E.biUnion L \ common L X).card)).2 C cs cc
    omega
  choose C cs cc eq using fun i : kids G X => witness G b L i.val (common L X)
  have cross (i) (hi : i ∈ K) (j) (hj : j ∈ K) (ne : i ≠ j)
      (u) (hu : u ∈ C i) (v) (hv : v ∈ C j) :=
    joined bi (cl i hi j hj ne) u (cs i hu) v (cs j hv)
  have dis : Set.PairwiseDisjoint (K : Set (kids G X)) C := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun u hu hv => (cross i hi j hj ne u hu u hv).ne rfl
  have clique : Clique G (K.biUnion C) := by
    intro u hu v hv ne
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,vj⟩ := mem_biUnion.mp hv
    by_cases ij : i = j
    · subst j; exact cc i u ui v vj ne
    exact cross i hi j hj ij u ui v vj
  have bs : K.biUnion C ⊆ X := by
    intro u hu
    obtain ⟨i,_,ui⟩ := mem_biUnion.mp hu
    exact (kid_mem.mp i.property).1.1 (cs i ui)
  let M (i) := (C i).biUnion L \ common L X
  have ub : (K.biUnion C).biUnion L \ common L X ⊆ K.biUnion M := by
    intro j hj
    obtain ⟨hits,nb⟩ := mem_sdiff.mp hj
    obtain ⟨u,hu,ju⟩ := mem_biUnion.mp hits
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,ui,ju⟩,nb⟩⟩
  have h := bound _ bs clique
  rw [sum_biUnion dis] at h
  simp_rw [eq] at h
  rw [sum_add_distrib] at h
  exact Nat.le_of_add_le_add_right (h.trans (Nat.add_le_add_left
    ((card_le_card ub).trans card_biUnion_le) _))
end PFive
