import SurfaceConcordance.SevenBallConnect
import Mathlib.Topology.TietzeExtension

/-! Collapse the new punctured summand into the old disk. This gives a geometric left inverse for the inclusion of every protected surface. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open Metric

theorem disk_tietze : TietzeExtension.{0,0} Disk4 := by
  letI : TietzeExtension.{0,0} (Euc 4) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  let f := fun x : Euc 4 => (max 1 ‖x‖)⁻¹ • x
  have pos (x : Euc 4) : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cf : Continuous f := by
    exact ((continuous_const.max continuous_norm).inv₀ (fun x => (pos x).ne')).smul continuous_id
  have into (x : Euc 4) : f x ∈ closedBall (0 : Euc 4) 1 := by
    rw [mem_closedBall,dist_zero_right]
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos x)),inv_mul_le_iff₀ (pos x),mul_one]
    exact le_max_right _ _
  let r : C(Euc 4,Disk4) := ⟨fun x => ⟨f x,into x⟩,cf.subtype_mk _⟩
  apply TietzeExtension.of_retract (⟨Subtype.val,continuous_subtype_val⟩ : C(Disk4,Euc 4)) r
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have hx : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
  change f x.val = x.val
  simp [f,max_eq_left hx]

variable {X Y W S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace S] {D : Disks 4 Unit X} {T : Disks 4 Unit Y}
    {ψ : Rim4 ≃ₜ Rim4}

/-- Works with any rim homeomorphism and any compact Hausdorff summand.
No simple connectivity of the second summand is needed. -/
theorem collapse [T2Space Y] [CompactSpace Y]
    (G : Six.Step W D T ψ) (E : Extension T) :
    ∃ p : C(W,X), (∀ x : D.remains, p (G.base x) = x.val) ∧
      ∀ y : T.remains, p (G.limb () y) ∈ range (D.e ()) := by
  letI := disk_tietze
  letI : CompactSpace T.remains := isCompact_iff_compactSpace.mp E.closed.isCompact
  have emb : IsClosedEmbedding (T.face plain ()) := by
    apply (T.face_cont plain ()).isClosedEmbedding
    intro x y h
    have e : rim x = rim y := T.inj () (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z : Disk4 => z.val) e)
  let a : C(Rim4,Disk4) := ⟨rim ∘ ψ,rim_cont.comp ψ.continuous⟩
  obtain ⟨e,agree⟩ := a.exists_extension' emb
  obtain ⟨p,hp,ht⟩ := G.lift (⟨Subtype.val,continuous_subtype_val⟩ : C(D.remains,X))
    (fun _ => (D.e ()).comp e) (fun _ z => congrArg (D.e ()) (congrFun agree z).symm)
  exact ⟨p,hp,fun y => ⟨e y,(ht () y).symm⟩⟩

theorem induced_injective (f : C(S,X)) (g : C(S,W)) (p : C(W,X))
    (h : ∀ x, p (g x) = f x) (s : S) (pi : Function.Injective (FundamentalGroup.map f s)) :
    Function.Injective (FundamentalGroup.map g s) := by
  have e : p.comp g = f := ContinuousMap.ext h
  subst f
  have map (u : FundamentalGroup S s) : FundamentalGroup.map (p.comp g) s u =
      FundamentalGroup.map p (g s) (FundamentalGroup.map g s u) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  intro u v eq
  apply pi
  rw [map,map,eq]

end SurfaceConcordance.GraphBuild.Stabilize
