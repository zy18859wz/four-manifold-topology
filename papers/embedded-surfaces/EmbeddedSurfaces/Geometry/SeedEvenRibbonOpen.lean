import EmbeddedSurfaces.Geometry.SeedEvenRibbonEmbedding

/-! Openness of the even ribbon on the entire surface, including both
changes of page. On the vertical wall the two page ribbons have precisely
the same trace, the two displaced southern endpoint intervals. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRibbon
open ProductMarking HeightBall FirstChords PolygonTransport EvenFirstCircuit PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable {g : ℕ} (i j : Fin g)
def inside : Set (surface g) := {y |
    (0<(pc y).2 ∧ (pc y).1∈pageBand i) ∨ ((pc y).2<1 ∧ (pc y).1∈pageBand j)}

private theorem panel_in (h b : Bool) (t s : unitInterval) (hs : 0<s ∧ s<1) :
    bank i j h b t s∈inside i j := by
  have k : quotient g (line (disk i j h) b t s)∈pageBand (disk i j h) := ⟨b,t,s,hs,rfl⟩
  change (0<(pc _).2 ∧ _ ) ∨ _; rw [pc_bank]
  cases h
  · exact Or.inr ⟨zero_lt_one,k⟩
  · exact Or.inl ⟨zero_lt_one,k⟩
private theorem rim_in (b : Bool) (t s : unitInterval) (hs : 0<s ∧ s<1) :
    side (g:=g) b t s∈inside i j := by
  have k : southMap g (endpoint g b s)∈feet g := ⟨b,s,hs,rfl⟩
  change (0<(pc _).2 ∧ _) ∨ _; rw [pc_side]
  by_cases pos : 0<unitInterval.symm t
  · exact Or.inl ⟨pos,foot_mem i k⟩
  · exact Or.inr ⟨lt_of_le_of_lt (le_of_not_gt pos) zero_lt_one,foot_mem j k⟩

private theorem from_tile (c : Tile) (s : unitInterval) (hs : 0<s ∧ s<1) : c.path i j s ∈ annulus i j '' HalfStrip.inner := by
  obtain ⟨z,hz⟩:=(tiles i j _).mpr ⟨c,rfl⟩
  exact ⟨(z,s),hs,DFunLike.congr_fun hz s⟩

private theorem from_rim {y : surface g} (h : (pc y).1∈feet g) : y∈annulus i j '' HalfStrip.inner := by
  obtain ⟨b,s,hs,h⟩:=h
  let t:=unitInterval.symm (pc y).2
  have e : y=side b t s := by
    apply pc_injective; rw [pc_side]
    exact Prod.ext h.symm (unitInterval.symm_symm _).symm
  exact e ▸ from_tile i j (.rim b t) s hs

theorem image_inner : annulus i j '' HalfStrip.inner=inside i j := by
  ext y
  constructor
  · rintro ⟨⟨z,s⟩,hs,rfl⟩
    obtain ⟨c,hc⟩:=(tiles i j _).mp (mem_range_self z)
    have k : annulus i j (z,s)=c.path i j s := (DFunLike.congr_fun hc s).symm
    rw [k]
    cases c with
    | panel h b t => exact panel_in i j h b t s hs
    | rim b t => exact rim_in i j b t s hs
  · rintro (⟨pos,upper⟩|⟨neg,lower⟩)
    · rcases (surfaceEquiv g y).property with (z|one)|per
      · exact (pos.ne' z).elim
      · obtain ⟨b,t,s,hs,e⟩:=upper
        have same : y=bank i j true b t s := by
          apply pc_injective; rw [pc_bank]; exact Prod.ext e.symm one
        exact same ▸ from_tile i j (.panel true b t) s hs
      · exact from_rim i j ((perimeter_iff i per).mp upper)
    · rcases (surfaceEquiv g y).property with (z|one)|per
      · obtain ⟨b,t,s,hs,e⟩:=lower
        have same : y=bank i j false b t s := by
          apply pc_injective; rw [pc_bank]; exact Prod.ext e.symm z
        exact same ▸ from_tile i j (.panel false b t) s hs
      · exact (neg.ne one).elim
      · exact from_rim i j ((perimeter_iff j per).mp lower)

theorem open_middle : IsOpen (annulus i j '' HalfStrip.inner) := by
  rw [image_inner]
  exact ((isOpen_lt continuous_const (continuous_snd.comp pc.continuous)).inter
    ((page_open i).preimage (continuous_fst.comp pc.continuous))).union
      ((isOpen_lt (continuous_snd.comp pc.continuous) continuous_const).inter
        ((page_open j).preimage (continuous_fst.comp pc.continuous)))
end EmbeddedSurfaces.Geometry.Seed.EvenRibbon
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.image_inner
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.open_middle
