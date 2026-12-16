module

public import Brunnian.Library.Satellites
public import Brunnian.Relative.Complete
public import Brunnian.Relative.ExteriorIndependence

/-!
# Corollary 4.5 with relative isotopy extension

The chart, capping data and meridian marking precede the choice of
exponents. The standard disk systems can be given either by a product
chart or by a simultaneous neat isotopy. Existence of a suitable
companion is used only by the last declaration.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Library KnotUnits Relative Relative.Uniform

/-- Use isotopy extension for neat tracks and stationary pieces as well
as for tracks in the interior. -/
structure Library.BoundaryGeometry : Prop where
  vk : CollaredVanKampen
  replace : SmoothReplacement
  disks : Disks.Parametrized
  trans : Curve.RelativeTransversality
  extend : SupportedIsotopyExtension
  tubes : TubularUniqueness handle (sphere 1)

theorem Library.BoundaryGeometry.base (g : BoundaryGeometry) : Geometry :=
  ⟨g.vk,g.replace,g.disks,g.trans,SupportedIsotopyExtension.interior g.extend,g.tubes⟩

namespace Paper

variable (g : BoundaryGeometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity)
    {M : Four} {K : Tubed M} {m : ℕ} {Δ : Fin m → Region}

include g s d l t r

theorem disk_construction (h : Hypothesis11 K) (hm : 2 ≤ m) (c : StandardChart Δ) :
    ∃ (T : Pattern c) (J : Tubed M) (H : Motion true (sphere 4) ∅),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧
      ∀ p : Fin m → ℕ, (∀ i, 0 < p i) →
        ∃ (D E : LinkData (Fin m)) (Z : Four)
          (S : Satellite J (axisWord p) T.U D) (R : Satellite K (axisWord p) T.U E),
          DoubleMember T H p Z S R :=
  all_tuples (g.base.spectrum s d l t r) g.extend g.disks h hm c

theorem corollary_4_5 (h : Hypothesis11 K) (hm : 2 ≤ m) (b : ParallelDisks Δ) :
    ∃ (c : StandardChart Δ) (T : Pattern c) (J : Tubed M) (H : Motion true (sphere 4) ∅)
      (D E : ℕ → LinkData (Fin m)) (Z : ℕ → Four)
      (S : ∀ n, Satellite J (axisWord (axisFamily m n)) T.U (D n))
      (R : ∀ n, Satellite K (axisWord (axisFamily m n)) T.U (E n)),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧
      (∀ n, DoubleMember T H (axisFamily m n) (Z n) (S n) (R n)) ∧
      SphereFamily D (fun _ => T.U) ∧ SphereFamily E (fun _ => T.U) ∧
      DiskFamily Δ (fun n => c.cut (D n)) Z :=
  corollary_4_5_full (g.base.spectrum s d l t r) g.extend g.disks h hm b

theorem infinite_disk_links_exist (existsK : CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (Δ : Fin m → Region) (L : ℕ → Fin m → Region) (Z : ℕ → Four),
      ParallelDisks Δ ∧ DiskFamily Δ L Z := by
  obtain ⟨Δ,hΔ⟩ := standard_exists (Fin m)
  let P := g.base.spectrum s d l t r
  obtain ⟨L,Z,f⟩ := Brunnian.infinite_disk_links_exist P (standard_relative P g.extend)
    existsK hm hΔ
  exact ⟨Δ,L,Z,(standard_iff_parallel (neat_extension g.extend)).mp hΔ,f⟩

end Paper
end Brunnian
