import SurfaceConcordance.BandSixCarry
import SurfaceConcordance.ImageAction

/-! Retain a path to the single fixed basepoint of the graph manifold.
After a homeomorphism homotopic to the identity, the moving basepoint
trace gives the new access path to the same detector. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation Geometric
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def rebaseLoop {X : Type*} [TopologicalSpace X] {x y : X} (a : Path x y)
    (g : FundamentalGroup X y) : FundamentalGroup X x :=
  .of (arr a ≫ g.asHom ≫ inv (arr a))

def DetectsAt (x : N) (χ : FundamentalGroup N x →* DihedralGroup 0) : Prop :=
  ∃ a : Path baseN x, ∀ g, χ g = detector (rebaseLoop a g)

theorem spatial_detects {S : Type} [TopologicalSpace S] {f : C(S,N)}
    {c : C(Cycle,S)} {s : S} (H : oldCircle.Homotopy (f.comp c)) (η : Path s (c 0)) :
    DetectsAt (f s) (spatialDetector H η) := by
  refine ⟨(accessPath H).trans (η.map f.continuous).symm,fun g => ?_⟩
  change detector (carry H η g) = _
  apply congrArg detector
  apply End.ext
  change _ = arr ((accessPath H).trans (η.map f.continuous).symm) ≫ g.asHom ≫
    inv (arr ((accessPath H).trans (η.map f.continuous).symm))
  rw [arr_trans,arr_symm]
  rfl

theorem move_map_back (h : N ≃ₜ N) (x : N) (g : FundamentalGroup N (h x)) :
    FundamentalGroup.map (homeoMap h) x (move_back h x g) = g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e : g = FundamentalGroup.fromPath ⟦γ⟧ := End.ext hγ.symm
  rw [e,move_back,FundamentalGroup.mapOfEq_apply]
  apply End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact h.apply_symm_apply (γ t)

theorem along_trace (h : N ≃ₜ N) (K : (ContinuousMap.id N).Homotopy (homeoMap h))
    (x : N) (g : FundamentalGroup N (h x)) :
    rebaseLoop (K.evalAt x) g = move_back h x g := by
  have e := conjugate_eval x K (move_back h x g)
  have hi (k : FundamentalGroup N x) : FundamentalGroup.map (ContinuousMap.id N) x k = k := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective k.toPath
    rw [show k = FundamentalGroup.fromPath ⟦γ⟧ from End.ext hγ.symm]
    rfl
  rw [hi,move_map_back] at e
  let p : Path x (h x) := K.evalAt x
  change (move_back h x g).asHom ≫ arr p = arr p ≫ g.asHom at e
  apply End.ext
  change arr p ≫ g.asHom ≫ inv (arr p) = _
  rw [← Category.assoc,← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem DetectsAt.move {x : N} {χ : FundamentalGroup N x →* DihedralGroup 0}
    (d : DetectsAt x χ) (h : N ≃ₜ N) (K : (ContinuousMap.id N).Homotopy (homeoMap h)) :
    DetectsAt (h x) (χ.comp (move_back h x)) := by
  obtain ⟨a,ha⟩ := d
  refine ⟨a.trans (K.evalAt x),fun g => ?_⟩
  rw [MonoidHom.comp_apply,ha,← along_trace h K]
  apply congrArg detector
  apply End.ext
  let p : Path x (h x) := K.evalAt x
  change arr a ≫ (arr p ≫ g.asHom ≫ inv (arr p)) ≫ inv (arr a) =
    arr (a.trans p) ≫ g.asHom ≫ inv (arr (a.trans p))
  simp only [arr_trans,IsIso.inv_comp,Category.assoc]

end SurfaceConcordance.GraphBuild.Cyclic
