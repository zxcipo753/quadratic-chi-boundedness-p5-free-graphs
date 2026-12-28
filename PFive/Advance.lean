module

public import PFive.Split

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s D X H : Finset V} {L : V → Finset J}
  {b : V → ℕ} {F : Finset (Packet V J)} {R : Finset J}

def pending (s : Finset V) (F : Finset (Packet V J)) :=
  s.powerset.filter fun D => ∃ p ∈ F, D ⊆ p.node

theorem advance (rows : Rows G b L s) (st : State G b L s F) {p : Packet V J} (hp : p ∈ F)
    (mx : ∀ q ∈ F, q.node.card ≤ p.node.card) (sz : 1 < p.node.card)
    {B : Finset (J × J)} (src : ∀ c ∈ B, ∃ q ∈ F, q.node = p.node ∧ c ∈ q.colors)
    {T : Finset (Packet V J)} (sp : Split G b L p.node B T) :
    ∃ U, State G b L s U ∧ pending s U ⊂ pending s F := by
  let X := p.node
  let U := (F.filter fun q => q.node ≠ X) ∪ T
  have mem q : q ∈ U ↔ (q ∈ F ∧ q.node ≠ X) ∨ q ∈ T := by simp only [U,mem_union,mem_filter]
  have val := st.good.1 p hp
  have full i (hi : i ∈ common L X) : ∃ q ∈ F, q.node = X ∧ i ∈ q.rows := by
    obtain ⟨q,hq,d,iq⟩ := st.sync p hp X ⟨Subset.refl _,val.1,module_self _ _,val.2.1⟩ i hi
    exact ⟨q,hq,(eq_of_subset_of_card_le d (mx q hq)).symm,iq⟩
  have less q (hq : q ∈ U) : ¬ X ⊆ q.node := by
    rcases (mem q).mp hq with ⟨a,b'⟩|t
    · exact fun sub => b' (eq_of_subset_of_card_le sub (mx q a)).symm
    exact (sp.inside q t).2.1.2
  have project q (hq : q ∈ U) : ∃ r ∈ F, q.node ⊆ r.node ∧ ModuleOn G r.node q.node := by
    rcases (mem q).mp hq with ⟨a,_⟩|t
    · exact ⟨q,a,Subset.refl _,module_self _ _⟩
    exact ⟨p,hp,(sp.inside q t).1.sub,(sp.inside q t).1.md⟩
  have carry q (hq : q ∈ F) D (d : Stop G q.node D) (lt : ¬ X ⊆ D)
      i (hi : i ∈ q.rows) : ∃ r ∈ U, D ⊆ r.node ∧ i ∈ r.rows := by
    by_cases e : q.node = X
    · have dx : Stop G X D := e ▸ d
      obtain ⟨r,hr,dr⟩ := sp.contain D dx ⟨dx.sub,lt⟩
      exact ⟨r,(mem r).mpr (.inr hr),dr,by
        rw [(sp.inside r hr).2.2,← show q.node = p.node from e]
        exact (st.good.1 q hq).2.2.2.1 hi⟩
    exact ⟨q,(mem q).mpr (.inl ⟨hq,e⟩),d.sub,hi⟩
  have cross q (hq : q ∈ F ∧ q.node ≠ X) t (ht : t ∈ T) i
      (iq : i ∈ q.rows) (it : i ∈ t.rows) u (uq : u ∈ q.node) (ut : u ∈ t.node) : False := by
    rw [(sp.inside t ht).2.2] at it
    obtain ⟨r,hr,e,ir⟩ := full i it
    have ur : u ∈ r.node := by rw [e]; exact (sp.inside t ht).1.sub ut
    exact hq.2 ((congrArg Packet.node (st.good.2.1 q hq.1 r hr i iq ir u uq ur)).trans e)
  have conflict q (hq : q ∈ F ∧ q.node ≠ X) t (ht : t ∈ T) u v (uv : G.Adj u v) c
      (a : Allowed L q u c) (z : Allowed L t v c) : False := by
    have it := z.2.1
    rw [(sp.inside t ht).2.2] at it
    have lift : ∃ r ∈ F, r.node = X ∧ Allowed L r v c := by
      have vx := (sp.inside t ht).1.sub z.1
      by_cases k : c.2 ∈ common L X
      · obtain ⟨r,hr,e,cr⟩ := src c (sp.trace t ht v c z k)
        exact ⟨r,hr,e,by rw [e]; exact vx,((st.good.1 r hr).color cr).1,z.2.2.1,fun _ => cr⟩
      obtain ⟨r,hr,e,ir⟩ := full c.1 it
      exact ⟨r,hr,e,by rw [e]; exact vx,ir,z.2.2.1,by rw [e]; exact fun h => (k h).elim⟩
    obtain ⟨r,hr,e,w⟩ := lift
    exact hq.2 ((congrArg Packet.node (st.good.2.2 q hq.1 r hr u v uv c a w)).trans e)
  refine ⟨U,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  · intro q hq
    exact ((mem q).mp hq).elim (fun h => st.good.1 q h.1) (sp.good.1 q)
  · intro q hq r hr i j k u a z
    rcases (mem q).mp hq with h|h <;> rcases (mem r).mp hr with l|l
    · exact st.good.2.1 q h.1 r l.1 i j k u a z
    · exact (cross q h r l i j k u a z).elim
    · exact (cross r l q h i k j u z a).elim
    exact sp.good.2.1 q h r l i j k u a z
  · intro q hq r hr u v uv c a z
    rcases (mem q).mp hq with h|h <;> rcases (mem r).mp hr with l|l
    · exact st.good.2.2 q h.1 r l.1 u v uv c a z
    · exact (conflict q h r l u v uv c a z).elim
    · exact (conflict r l q h v u uv.symm c z a).elim
    exact sp.good.2.2 q h r l u v uv c a z
  · intro q hq i hi
    rcases (mem q).mp hq with h|h
    · exact st.live q h.1 i hi
    rw [(sp.inside q h).2.2] at hi
    obtain ⟨r,hr,e,ir⟩ := full i hi
    have t := st.live r hr i ir
    rw [e] at t
    exact (sp.inside q h).1.up t.sub t.md
  · intro u hu i hi
    obtain ⟨q,hq,uq,iq⟩ := st.cover u hu i hi
    obtain ⟨r,hr,ur,ir⟩ := carry q hq _ (stop_single G uq)
      (fun k => sz.not_ge (by simpa [X] using card_le_card k)) i iq
    exact ⟨r,hr,ur (mem_singleton_self _),ir⟩
  · intro q hq D d i hi
    obtain ⟨r,hr,sub,md⟩ := project q hq
    obtain ⟨w,hw,dw,iw⟩ := st.sync r hr D (d.up sub md) i hi
    obtain ⟨t,ht,dt,it⟩ := carry w hw D
      (by
        have a := st.live w hw i iw
        have z := st.live r hr _ (st.good.1 r hr).2.2.1.choose_spec
        have dr := (d.up sub md).up z.sub z.md
        exact (rows.transfer _ i D dr hi).down dw a.sub)
      (fun k => less q hq (k.trans d.sub)) i iw
    exact ⟨t,ht,dt,it⟩
  · intro D hd
    obtain ⟨ds,q,hq,dq⟩ := mem_filter.mp hd
    obtain ⟨r,hr,sub,_⟩ := project q hq
    exact mem_filter.mpr ⟨ds,r,hr,dq.trans sub⟩
  intro sub
  have hp' : X ∈ pending s F := mem_filter.mpr
    ⟨mem_powerset.mpr (val.sub (st.live p hp)),p,hp,Subset.refl _⟩
  obtain ⟨q,hq,k⟩ := (mem_filter.mp (sub hp')).2
  exact less q hq k
end PFive
