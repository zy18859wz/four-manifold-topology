import ArcMarkedCircularInterval
import EmbeddedSurfaces.Geometry.RimTransverseLoop

/-! On an interior turn of any smooth surgery collar the transverse
height in another collar is smooth wherever the physical charts overlap. -/
noncomputable section
open Set Function Topology Manifold Filter ContinuousMap
open scoped Manifold ContDiff unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked

theorem smooth_height {S : ClosedOriented 2} (A D : Site S) (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : traversal (AnnularCut.core D.cylinder) u∈ A.annulus.source) :
    ContDiffAt ℝ 1 (A.height (traversal (AnnularCut.core D.cylinder))) (u:ℝ) := by
  let p : ℝ→Annulus := fun t=>(Circle.exp (2*Real.pi*t),0)
  have sp : ContMDiff 𝓘(ℝ,ℝ) annulusModel 1 p := by
    exact (contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_id)).prodMk contMDiff_const
  have sd : ContMDiff annulusModel (𝓡 2) 1 D.cylinder :=
    (contMDiffOn_univ.mp (D.full ▸ D.annulus.contMDiffOn_invFun)).of_le (by decide)
  have orig : D.cylinder (p u)∈A.annulus.source := hit
  have sa := A.annulus.contMDiffOn_toFun.contMDiffAt (A.annulus.open_source.mem_nhds orig)
  have sdAt : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) 1 (D.cylinder ∘ p) (u:ℝ) := (sd.comp sp).contMDiffAt
  have sas : ContMDiffAt 𝓘(ℝ,ℝ) annulusModel 1 (A.annulus ∘ (D.cylinder ∘ p)) (u:ℝ) :=
    (sa.of_le (show (1:ℕ∞ω)≤∞ by decide)).comp (u:ℝ) sdAt
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) 1 (fun t=> (A.annulus (D.cylinder (p t))).2) (u:ℝ) :=
    contMDiffAt_snd.comp (u:ℝ) sas
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds left right] with t ht
  unfold Site.height
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  rfl

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.smooth_height
