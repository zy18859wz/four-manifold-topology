module

public import Brunnian.Rounding.Away
public import Brunnian.Rounding.Compose

/-!
# Ambient straightening at the two attaching circles

An arbitrary attachment satisfying the set-theoretic and smooth
embedding conditions of Bing.Joining admits a supported rounding.
The two motions are composed in the containing three-manifold. The
intrinsic edge of the rounded region is the image of the specified
piecewise boundary, including both transported attaching circles.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing

open Set Function Bend

namespace Bend

variable {N : Region} {b h : V → V} {s : ℝ}

theorem rim_in_ball (a : EndFace N b h s) : (h ∘ panel s) '' sphere 1 ⊆ b '' disk 3 :=
  (image_mono (sphere_disk_subset 1)).trans (a.face.trans (image_mono (sphere_disk_subset 2)))

theorem closed_rim (a : EndFace N b h s) (hs : s^2 = 1) :
    IsClosed ((h ∘ panel s) '' sphere 1) := by
  rw [image_comp]
  have k : panel s '' sphere 1 ⊆ bar :=
    (image_mono (sphere_disk_subset 1)).trans (panel_subset hs)
  exact ((compact_rim s).image_of_continuousOn
    (a.bridge.smooth.continuousOn.mono k)).isClosed

end Bend

theorem standard_straightening : Straightening := by
  intro N b c h m a U hu e
  obtain ⟨p⟩ := front_wedge m a
  obtain ⟨q⟩ := back_wedge m a
  have k := n_closed m
  have s := (boundary_sub b c h).trans a.sub
  have d := a.apart.mono (rim_in_ball a.front) (rim_in_ball a.back)
  obtain ⟨H,r⟩ := combine_on a.sub s d (closed_rim a.front (by norm_num))
    (closed_rim a.back (by norm_num)) hu e (fun _ => p.rounds k a.sub s)
    (fun _ => q.rounds k a.sub s) (fun _ => away a p q)
  refine ⟨H,⟨⟨by decide,by decide,fun _ hx => (r _ hx).1⟩,?_⟩⟩
  exact Subset.antisymm (fun _ hx => (r _ hx.1).2.mp hx)
    (fun _ hx => (r _ (image_mono (boundary_sub b c h) hx)).2.mpr hx)

end Brunnian.Bing
