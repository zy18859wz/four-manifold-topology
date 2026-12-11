import SurfaceConcordance.FamilyTracks
import SurfaceConcordance.FamilyTransverse

/-! Enumeration and transversality for the superposed annular tracks. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)

variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)


theorem ce (i : ↥(L ∆ R)) : Continuous (circle B disj L R sm ef i) := by
  unfold circle Patch.point Patch.site
  fun_prop

theorem inj (i : ↥(L ∆ R)) : Function.Injective (circle B disj L R sm ef i) :=
  fun _ _ h => (B i.val).site_injective (congrArg (fun q => q.val.1.1) h)

theorem sw (i : ↥(L ∆ R)) (x : UnitAddCircle) :
    circle B disj L R sm ef i (x+half) = (circle B disj L R sm ef i x).swap := by
  apply Subtype.ext
  change ((B i.val).point (x+half),(B i.val).point ((x+half)+half)) = (_, (B i.val).point x)
  rw [add_assoc,half_add_half,add_zero]
  rfl

theorem sep (i j : ↥(L ∆ R)) (x y : UnitAddCircle)
    (e : circle B disj L R sm ef i x = circle B disj L R sm ef j y) : i = j := by
  have h : (B i.val).site x = (B j.val).site y := congrArg (fun q => q.val.1.1) e
  apply Subtype.ext
  apply same B disj (x:=f ((B i.val).site x)) (inP B (mem_range_self _))
  rw [h]
  exact inP B (mem_range_self _)

theorem cover (q : OrderedDouble (track B L R disj sm ef).map) :
    ∃ i x, circle B disj L R sm ef i x = q := by
  obtain ⟨i,x,a,b⟩ := pairs B disj L R ef.isEmbedding.injective (z:=q.val.1) (w:=q.val.2)
    q.property.1 q.property.2
  exact ⟨i,x,Subtype.ext (Prod.ext a.symm b.symm)⟩

theorem generic : Generic (track B L R disj sm ef) := by
  refine ⟨(smooth B disj L R sm ef).prodMk contMDiff_snd,fun q => ?_⟩
  obtain ⟨i,x,rfl⟩ := cover B disj L R sm ef q
  exact diagonal_regular B disj L R sm ef i.val i.property x

theorem count : totalCrossings (track B L R disj sm ef) = ((L ∆ R).card : ℕ∞) :=
  Toggle.total_eq _ (L ∆ R) (circle B disj L R sm ef) (ce B disj L R sm ef) (inj B disj L R sm ef) (sw B disj L R sm ef) (sep B disj L R sm ef) (cover B disj L R sm ef)

theorem all_cross (k : ConnectedComponents (UnorderedDouble (track B L R disj sm ef).map)) :
    Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k) :=
  Toggle.all_exchange (circle B disj L R sm ef) (ce B disj L R sm ef) (inj B disj L R sm ef) (sw B disj L R sm ef) (sep B disj L R sm ef) (cover B disj L R sm ef) k

theorem all_circles :
    Nonempty (↥(L ∆ R) ≃ ConnectedComponents (UnorderedDouble (track B L R disj sm ef).map)) :=
  ⟨Equiv.ofBijective _ (Toggle.components_bijective (circle B disj L R sm ef) (ce B disj L R sm ef) (inj B disj L R sm ef) (sw B disj L R sm ef) (sep B disj L R sm ef) (cover B disj L R sm ef))⟩

theorem member_injective : Function.Injective (member B L disj sm ef) := by
  intro x y h
  by_contra ne
  obtain ⟨i,_⟩ := pairs B disj L L ef.isEmbedding.injective (z:=(x,0)) (w:=(y,0))
    (fun e => ne (congrArg Prod.fst e)) (Prod.ext h rfl)
  simpa using i.property

theorem fixed (U : Set S) (away : ∀ i, Disjoint U (B i).active)
    {x : S} (hx : x ∈ U) (t : I) : (track B L R disj sm ef).map (x,t) = (f x,t) := by
  refine Prod.ext (stationary B L R ?_ t) rfl
  intro e
  obtain ⟨i,_,h⟩ := mem_iUnion₂.mp e
  exact Set.disjoint_left.mp (away i) hx h

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]

theorem member_embedding : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (member B L disj sm ef) := by
  exact ⟨slice_immersion B disj L L sm ef 0,
    ((member B L disj sm ef).continuous.isClosedEmbedding (member_injective B disj L sm ef)).isEmbedding⟩

theorem regular (t : I) : IsImmersion (𝓡 2) (𝓡 4) ∞
    (fun x => ((track B L R disj sm ef).map (x,t)).1) :=
  slice_immersion B disj L R sm ef t

end SurfaceConcordance.Band.Family
