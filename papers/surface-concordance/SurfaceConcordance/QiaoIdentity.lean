import SurfaceConcordance.QiaoRetraction
import SurfaceConcordance.OrientedTransverse

/-! The signed height identity expressed directly in Qiao's unsplit group.
The inclusion has a left inverse on the image of the obstruction vector. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Raised Qiao
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) {f g : C(S,X)}
    (A : Track f g) (base : S) {x : X} (b : Path x (f base))

def qiaoIota : ObstructionVector (surfaceImage f base b) →+
    Qiao.Target (ambientGroup (coverFor base b).projection (coverFor base b).point) :=
  let C := coverFor base b
  (Qiao.inclusion C.projection C.point).comp C.vectorEquiv.symm.toAddMonoidHom

theorem qiaoIota_injective : Function.Injective (qiaoIota base b) :=
  (Qiao.inclusion_injective _ _).comp (coverFor base b).vectorEquiv.symm.injective

variable [PathConnectedSpace (S × I)] (fi : Function.Injective f) (gi : Function.Injective g)
    (reg : Generic A) (h : C(S × I,ℝ)) (s : Raised.Small h)
    (imm : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ r, HeightSigns.frameVolume (doubleMatrix o w A.map h r) ≠ 0)
    [Finite (UnorderedDouble (circleMap A.map h))]
    (ν : Path ((coverFor base b).point,(0:ℝ)) (productLift h (initialPathLift A base b) (base,0)))

def qiaoMu :=
  let C := coverFor base b
  Qiao.mu (circleMap A.map h) (circleSign o w A.map h s)
    (productProjection C.projection) (C.point,0) (productLift h (initialPathLift A base b))
    (productLift_projects A.map h C.projection _ (initialPathLift_projects A base b)) (base,0) ν

include imm transverse in
/-- For every choice of access path upstairs, the actual signed sum of
the images of paths on the two sheets equals the injected obstruction. -/
theorem qiao_height :
    qiaoMu o w A base b h s ν = qiaoIota base b (q A base b fi gi reg) := by
  obtain ⟨fin,eq⟩ := height_of_transverse o w A base b fi gi reg h s imm transverse
  let K := coverFor base b
  let L := initialPathLift A base b
  let proj := initialPathLift_projects A base b
  let v := q A base b fi gi reg
  have split : circleSignedSum o w A.map h s K.projection K.point L proj =
      SignedTarget.iota _ (K.vectorEquiv.symm v) := by
    apply K.signedEquiv.injective
    rw [K.signedEquiv_iota,AddEquiv.apply_symm_apply]
    exact eq
  exact (push_sum o w A.map h s K.projection K.point L proj (base,0) ν).symm.trans
    (congrArg (push K.projection K.point) split)

include imm transverse in
theorem qiao_zero_iff :
    qiaoMu o w A base b h s ν = 0 ↔ q A base b fi gi reg = 0 := by
  rw [qiao_height o w A base b fi gi reg h s imm transverse ν]
  exact map_eq_zero_iff _ (qiaoIota_injective base b)

end SurfaceConcordance.Geometric
