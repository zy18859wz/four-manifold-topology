import SurfaceConcordance.EightQiaoTarget
import SurfaceConcordance.QiaoApply

/-! The actual two projections and mathlib's integer winding number give
the splitting. The product cover uses the initial lift, also for tracks
that run around the circle several times. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised CategoryTheory
open GraphBuild.Separation.Rotate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] (p : C(E,X)) (v : E)

def projections (x : X × Raised.Circle) :
    FundamentalGroup (X × Raised.Circle) x ≃* FundamentalGroup X x.1 × Multiplicative ℤ :=
  (assemble x).symm.trans ((MulEquiv.refl _).prodCongr (AddCircle.windingNumberIso x.2))

theorem projections_apply (x : X × Raised.Circle) (a : FundamentalGroup (X × Raised.Circle) x) :
    projections x a = (FundamentalGroup.map ContinuousMap.fst x a,
      Multiplicative.ofAdd (AddCircle.windingNumber (FundamentalGroup.map ContinuousMap.snd x a))) :=
  rfl

theorem projections_zero (a : FundamentalGroup X (p v)) :
    projections (productProjection p (v,0)) (ambientHom p v a) = (a,1) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have e : FundamentalGroup.fromPath ⟦γ⟧ = a := End.ext hγ
  subst a
  apply Prod.ext
  · rfl
  · exact map_one (AddCircle.windingNumberIso (((0:ℝ) : Raised.Circle)))

theorem product_image (a) :
    a ∈ ambientGroup p v ↔
      (projections (productProjection p (v,0)) a).1 ∈ pointedSubgroup p v ∧
      (projections (productProjection p (v,0)) a).2 = 1 := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := zeroReal_surjective v b
    have eq : FundamentalGroup.map (productProjection p) (v,0)
        (FundamentalGroup.map (zeroReal E) v c) = ambientHom p v (FundamentalGroup.map p v c) :=
      (map_comp (zeroReal E) (productProjection p) v c).symm.trans (map_comp p (zeroCircle X) v c)
    rw [eq,projections_zero]
    exact ⟨⟨_,rfl⟩,rfl⟩
  · rintro ⟨⟨b,hb⟩,hs⟩
    have eq : ambientHom p v (FundamentalGroup.map p v b) = a := by
      exact (projections (productProjection p (v,0))).injective
        ((projections_zero p v _).trans (Prod.ext hb hs.symm))
    exact eq ▸ mapsSubgroup p v _ ⟨b,rfl⟩

def iso : Target (ambientGroup p v) ≃+ SignedTarget.Target (pointedSubgroup p v) :=
  comparison _ _ _ (product_image p v)

def index : Label (ambientGroup p v) → SignedTarget.Index (pointedSubgroup p v) :=
  split _ _ _ (product_image p v)

theorem index_loop (a : FundamentalGroup (X × Raised.Circle) (productProjection p (v,0))) :
    index p v (label _ a) =
      (label _ (FundamentalGroup.map ContinuousMap.fst _ a),
       AddCircle.windingNumber (FundamentalGroup.map ContinuousMap.snd _ a)) := rfl

theorem index_reverse (d) :
    index p v (reverseLabel _ d) = SignedTarget.reverse _ (index p v d) :=
  split_reverse _ _ _ (product_image p v) _

theorem iso_basis (d) : iso p v (basis _ d) = SignedTarget.basisClass _ (index p v d) :=
  comparison_basis _ _ _ (product_image p v) _

theorem iso_zero_winding (d : Label (pointedSubgroup p v)) :
    iso p v (push p v (SignedTarget.basisClass _ (d,0))) = SignedTarget.basisClass _ (d,0) := by
  unfold push
  rw [transfer_zero_winding, iso_basis]
  obtain ⟨a,rfl⟩ := Quotient.exists_rep d
  change SignedTarget.basisClass _ (split _ _ _ (product_image p v) (label _ (ambientHom p v a))) = _
  rw [split_label, projections_zero]; rfl

end SurfaceConcordance.Qiao.Full
