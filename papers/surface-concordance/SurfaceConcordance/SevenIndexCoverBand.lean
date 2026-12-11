import SurfaceConcordance.SevenIndexCoverDouble
import SurfaceConcordance.SevenIndexBand
import SurfaceConcordance.BandSixStrip

/-! A turn around the actual embedded band, based at its rim. The lift
of its projection joins the two specified sheets. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle.Double
open Set Topology Band
open GraphBuild.Cyclic (toAnn toAnn_cont toAnn_fiber toAnn_val)
open Sum.Glue.Six (Bit oddBit odd_ne)
open scoped Classical
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}
  (D : Double π) (c : C(UnitAddCircle,E)) (odd : ∀ u,c (u + half) = D.deck (c u)) (r : I)

/-- The strip parameters use the same direction and period as IsCore. -/
def bandRead : C(Cylinder,D.Total) :=
  ⟨D.mobius c odd r ∘ Klein.reflect.q ∘ toAnn,
    (D.mobius c odd r).continuous.comp (Klein.reflect.continuous_q.comp toAnn_cont)⟩

theorem read_rim (u : UnitAddCircle) : D.bandRead c odd r (u,1) = D.lift r (c u) := by
  have h : toAnn (u,1) = (0,u) :=
    Prod.ext (Subtype.ext (by rw [toAnn_val (x:=(u,1)) ⟨mem_univ _,by norm_num,le_rfl⟩]; norm_num)) rfl
  change D.mobius c odd r (Klein.reflect.q (toAnn (u,1))) = _
  rw [h]
  exact D.mobius_rim c odd r u

theorem read_center : D.bandRead c odd r (half,0) = D.bandRead c odd r (0,0) := by
  change D.mobius c odd r (Klein.reflect.q (toAnn (half,0))) =
    D.mobius c odd r (Klein.reflect.q (toAnn (0,0)))
  apply congrArg (D.mobius c odd r)
  apply (toAnn_fiber (half,0) ⟨mem_univ _,by norm_num,by norm_num⟩ (0,0)
    ⟨mem_univ _,by norm_num,by norm_num⟩).mpr
  exact .inr (Prod.ext half_add_half.symm (by simp [twist]))

def bandRadius : Path (D.lift r (c 0)) (D.bandRead c odd r (0,0)) where
  toFun t := D.bandRead c odd r (0,1-t.val)
  continuous_toFun := (D.bandRead c odd r).continuous.comp (by fun_prop)
  source' := by simp [read_rim]
  target' := by simp

def centralLap : Path (D.bandRead c odd r (0,0)) (D.bandRead c odd r (0,0)) where
  toFun t := D.bandRead c odd r (((t.val/2:ℝ):UnitAddCircle),0)
  continuous_toFun := (D.bandRead c odd r).continuous.comp (by fun_prop)
  source' := by simp
  target' := D.read_center c odd r

def ray : Path (D.lift r (c 0)) (D.bandRead c odd r (0,0)) :=
  ((Path.refl (D.lift r (c 0))).trans ((Path.refl (c 0)).map (D.lift r).continuous)).trans
    (D.bandRadius c odd r)

def bandElement : FundamentalGroup D.Total (D.lift r (c 0)) :=
  basedLoop ((D.ray c odd r).trans (D.centralLap c odd r)) (D.ray c odd r)

/-- The same element is read by every genuine neighbourhood chart agreeing
with the central band on its strip. This uses only the restriction at height zero. -/
theorem band_is_core {M : Type*} [TopologicalSpace M] (j : C(M × ℝ,D.Total))
    (b : Cylinder → M) (eq : ∀ z ∈ strip, j (b z,0) = D.bandRead c odd r z) :
    IsCore j b (ContinuousMap.id _) (D.lift r) (c 0) (Path.refl _) (D.bandElement c odd r) := by
  have h := eq (0,0) ⟨mem_univ _,by norm_num,by norm_num⟩
  refine ⟨c 0,Path.refl _,(D.bandRadius c odd r).cast rfl h,
    (D.centralLap c odd r).cast h h,?_,?_,?_⟩
  · intro t
    exact (eq (0,1-t.val) ⟨mem_univ _,by linarith [t.property.2],by linarith [t.property.1]⟩).symm
  · intro t
    exact (eq (_,0) ⟨mem_univ _,by norm_num,by norm_num⟩).symm
  · dsimp only
    rw [bandElement,Family.basedLoop_path,Family.basedLoop_path]
    apply congrArg FundamentalGroup.fromPath
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    simp only [ray,Path.trans_apply,Path.symm_apply]
    split_ifs <;> rfl

def liftedLap (odd : ∀ u,c (u + half) = D.deck (c u)) : Path (c 0) (D.deck (c 0)) where
  toFun t := c (((t.val/2:ℝ):UnitAddCircle))
  continuous_toFun := c.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa [half] using odd 0

theorem ray_projects (t : I) : D.projection (D.ray c odd r t) = π (c 0) := by
  rw [ray,Path.trans_apply]
  split
  · rw [Path.trans_apply]
    split <;> rfl
  · rfl

theorem band_odd : D.character (c 0) (FundamentalGroup.map D.projection _
    (D.bandElement c odd r)) = oddBit := by
  let u := D.ray c odd r
  let k := D.centralLap c odd r
  let a := D.liftedLap c odd
  let P := ((Path.refl (c 0)).trans a).trans (Path.refl (D.deck (c 0)))
  let L := (u.trans k).trans u.symm
  have h (t : I) : π (P t) = D.projection (L t) := by
    unfold P L
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rw [Path.trans_apply,Path.trans_apply]
      split
      · exact (D.ray_projects c odd r _).symm
      · rfl
    · exact (((D.fibers (c 0) _).mpr (.inr rfl)).symm).trans (D.ray_projects c odd r _).symm
  apply (D.character_odd (c 0) _).mpr
  rw [bandElement,Family.basedLoop_path]
  exact (D.covering.monodromy_eq_apply_one (γ:=L.map D.projection.continuous)
    (Γ:=P.toContinuousMap) (e:=⟨c 0,rfl⟩) (funext h) P.source).trans P.target

theorem band_label [T2Space E] [PathConnectedSpace E] :
    let H := surfaceImage (D.lift r) (c 0) (Path.refl _)
    let u := D.bandElement c odd r
    u ∉ H ∧ label H u ≠ label H 1 ∧ reverseLabel H (label H u) = label H u ∧
      (∀ z : Label H, z ≠ label H 1 → z = label H u) ∧
      Nonempty (ObstructionVector H ≃+ ZMod 2) := by
  obtain ⟨_,_,_,ker,idx,_,_⟩ :=
    D.embedded_index D.projection D.zeroSection D.contract D.section_id (D.lift r) (D.lift_over r) (c 0)
  let H := surfaceImage (D.lift r) (c 0) (Path.refl _)
  let u := D.bandElement c odd r
  have no : u ∉ H := by
    intro hu
    have h : D.character (c 0) (projectedHom π D.projection (D.lift r) (D.lift_over r) (c 0) u) = 1 :=
      (show H = _ from ker).le hu
    have eh : projectedHom π D.projection (D.lift r) (D.lift_over r) (c 0) =
        FundamentalGroup.map D.projection (D.lift r (c 0)) := project_refl D.projection (D.lift r) _
    rw [eh] at h
    exact odd_ne ((D.band_odd c odd r).symm.trans h)
  have ne : label H u ≠ label H 1 := fun e => no ((label_identity_iff _ _).mp e)
  exact ⟨no,ne,IndexTwo.selfDual idx _,fun _ h => IndexTwo.unique_nonidentity idx h ne,
    ⟨IndexTwo.vectorEquiv idx⟩⟩

end SurfaceConcordance.DiskBundle.Double
