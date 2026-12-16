module

public import Brunnian.AppendixTube.Subcut
public import Brunnian.AppendixTube.Curve

/-!
# Regularity along the terminal sphere

On the radial curve, inside the available band, the cutting function
is r² − t². Taking r strictly between zero and the end of the band
provides a curve on both sides of the new boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes.Reassembled
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

attribute [local instance] Seifert.topology Seifert.hausdorff Seifert.countable
  Seifert.charts Seifert.manifold

variable {n m : ℕ} {L : Link n m} {T : Tubes L} {V : Fin m → Seifert n} {r R : ℝ}

theorem regular (s : T.Reassembled V R) (ht : T.Smooth) (hr : 0 < r) (l : r < R)
    (i : Fin m) (x : (V i).M) (a : (V i).f x ∈ T.edge i r) :
    Surjective (mvfderiv (𝓡 (n+1)) (T.stop i r ∘ (V i).f) x) := by
  obtain ⟨u,e⟩ := a
  let φ (t : ℝ) := T.map i (u,t • minus.val)
  have sm : ContMDiff 𝓘(ℝ,ℝ) (𝓡 (n+2)) ∞ φ :=
    (ht i).contMDiff.comp (contMDiff_const.prodMk (axis_smooth minus).contMDiff)
  have near : ∀ᶠ t in 𝓝 r, 0 < t ∧ t < R :=
    (lt_mem_nhds hr : ∀ᶠ t in 𝓝 r, 0 < t).and (gt_mem_nhds l)
  apply rank_curve (T.stop_smooth ht i r) (V i).embedded hr sm e
  · filter_upwards [near] with t h
    exact image_subset_range _ _ (s.radial_mem i u h.1.le h.2.le)
  filter_upwards [near] with t h
  have k : ‖t • minus.val‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg h.1.le,Circle.norm_coe,mul_one]
  change T.stop i r (T.map i (u,t • minus.val)) = _
  rw [T.stop_map,Stop.near r (k.le.trans (h.2.le.trans s.small))]
  exact congrArg (fun q => r^2 - q^2) k

end Brunnian.AppendixTube.Tubes.Reassembled
