import SurfaceConcordance.BandSixCore

/-! The spatial projection is a retraction taking the actual surface
subgroup into the original one, hence it detects every required inequality. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

open CategoryTheory
variable (f : C(S,N)) (s : S)

theorem bare (g : FundamentalGroup S s) :
    surfaceHom f s (Path.refl (f s)) g = FundamentalGroup.map f s g := by
  apply End.ext
  change 𝟙 _ ≫ (FundamentalGroup.map f s g).asHom ≫ inv (𝟙 _) = _
  simp

abbrev proj := FundamentalGroup.map (ContinuousMap.fst : C(N × Ang,N)) (zero f s)
abbrev up := FundamentalGroup.map (zeroIn N) (f s)

theorem proj_sub (g) (hg : g ∈ baseGroup (zero f) s) : proj f s g ∈ baseGroup f s := by
  obtain ⟨k,rfl⟩ := hg
  refine ⟨k,?_⟩
  rw [bare,bare]
  exact Qiao.map_comp (zero f) ContinuousMap.fst s k

theorem up_out {t : FundamentalGroup N (f s)} (ht : t ∉ baseGroup f s) :
    up f s t ∉ baseGroup (zero f) s := by
  intro h
  have hh := proj_sub f s _ h
  rw [show proj f s (up f s t) = t from retract (A:=Ang) _ _] at hh
  exact ht hh

theorem up_reflect {t u : FundamentalGroup N (f s)}
    (h : label (baseGroup (zero f) s) (up f s t) = label _ (up f s u)) :
    label (baseGroup f s) t = label _ u := by
  have hh := congrArg (Qiao.onLabel _ _ (proj f s) (proj_sub f s)) h
  change label (baseGroup f s) (proj f s (up f s t)) = label _ (proj f s (up f s u)) at hh
  rw [show proj f s (up f s t) = t from retract (A:=Ang) _ _,
      show proj f s (up f s u) = u from retract (A:=Ang) _ _] at hh
  exact hh

def idx (n : ℕ+) := n.val - 1

theorem idx_inj : Function.Injective idx := by
  intro i j h
  apply Subtype.ext
  unfold idx at h
  exact (Nat.sub_add_cancel i.property).symm.trans ((congrArg (· + 1) h).trans
    (Nat.sub_add_cancel j.property))

end SurfaceConcordance.GraphBuild.Separation

