import SurfaceConcordance.EightQiaoProduct

/-! Spatial projection and a normalized angular lift for an arbitrary track.
Only the initial angle is prescribed upstairs. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

def flat (f : C(S,X)) : C(S,X × Raised.Circle) :=
  f.prodMk (.const S 0)

variable {f g : C(S,X)} (F : Track (flat f) (flat g))

def spatial : Track f g where
  map := ⟨fun u => ((F.map u).1.1,(F.map u).2),F.map.continuous.fst.fst.prodMk F.map.continuous.snd⟩
  bottom := F.bottom.mono fun _ e z => congrArg (fun y => (y.1.1,y.2)) (e z)
  top := F.top.mono fun _ e z => congrArg (fun y => (y.1.1,y.2)) (e z)
  interior := F.interior

def angleMap : C(I × S,Raised.Circle) :=
  ⟨fun u => (F.map (u.2,u.1)).1.2,F.map.continuous.fst.snd.comp (continuous_snd.prodMk continuous_fst)⟩

theorem angle_initial (z : S) : angleMap F (0,z) = (((0:ℝ)) : Raised.Circle) := by
  change (F.map (z,0)).1.2 = _
  rw [F.bottom.self_of_nhds z,AddCircle.coe_zero]; rfl

def angle : C(S × I,ℝ) :=
  ((AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy (angleMap F) (.const S 0)
    (angle_initial F)).comp ⟨Prod.swap,continuous_swap⟩

theorem angle_lifts (u) : (angle F u : Raised.Circle) = (F.map u).1.2 :=
  congrFun ((AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy_lifts
    (angleMap F) (.const S 0) (angle_initial F)) (u.2,u.1)

theorem angle_zero (z : S) : angle F (z,0) = 0 :=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy_zero
    (angleMap F) (.const S 0) (angle_initial F) z

theorem angle_recover : circleMap (spatial F).map (angle F) = F.map :=
  ContinuousMap.ext fun u => Prod.ext (Prod.ext rfl (angle_lifts F u)) rfl

def drop (r : OrderedDouble F.map) : OrderedDouble (spatial F).map :=
  ⟨r.val,r.property.1,congrArg (fun y => (y.1.1,y.2)) r.property.2⟩

theorem delta_zero (r : OrderedDouble F.map) :
    (delta (spatial F).map (angle F) (drop F r) : Raised.Circle) = 0 := by
  unfold delta
  rw [AddCircle.coe_sub,angle_lifts,angle_lifts]
  exact sub_eq_zero.mpr (congrArg (fun y => y.1.2) r.property.2)

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)

def frame (r : OrderedDouble F.map) : HeightSigns.Six :=
  let A := (spatial F).map
  let y := (A r.val.1).1
  joinSheets (sheetDerivative o w A (angle F) r.val.1 y) (sheetDerivative o w A (angle F) r.val.2 y)

def sign (r : OrderedDouble F.map) : ℤ := integerSign (HeightSigns.frameVolume (frame F o w r))

theorem frame_swap (r : OrderedDouble F.map) :
    frame F o w r.swap = (frame F o w r).submatrix id HeightSigns.switchSheets := by
  change joinSheets (sheetDerivative _ _ _ _ _ ((spatial F).map r.val.2).1)
    (sheetDerivative _ _ _ _ _ ((spatial F).map r.val.2).1) = _
  have e : (spatial F).map r.val.1 = (spatial F).map r.val.2 := (drop F r).property.2
  rw [← e]
  exact joinSheets_swap _ _

theorem sign_swap (r : OrderedDouble F.map) : sign F o w r.swap = -sign F o w r := by
  unfold sign
  rw [frame_swap, HeightSigns.frameVolume_eq, HeightSigns.det_switchSheets,
    HeightSigns.frameVolume_eq,integerSign_neg]

theorem sign_value (r : OrderedDouble F.map) (tr : HeightSigns.frameVolume (frame F o w r) ≠ 0) :
    sign F o w r = 1 ∨ sign F o w r = -1 := by
  unfold sign integerSign
  rcases tr.lt_or_gt with e|e
  · exact Or.inr (by simp [not_lt.mpr e.le,e])
  · exact Or.inl (by simp [e])

theorem lifted_immersion [IsManifold (𝓡 4) ∞ X] (imm : IsCircleImmersion F.map) :
    ContMDiff (cyl 2) raisedTrackModel ∞ (Raised.map (spatial F).map (angle F)) ∧
    ∀ u, Function.Injective (mfderiv (cyl 2) raisedTrackModel (Raised.map (spatial F).map (angle F)) u) := by
  have test (u) := (isCircleImmersion_iff_branches _).mp imm u (angle F)
    (angle F).continuous.continuousAt (Eventually.of_forall (angle_lifts F))
  exact ⟨fun u => (test u).1,fun u => (test u).2⟩

end SurfaceConcordance.Qiao.Full
