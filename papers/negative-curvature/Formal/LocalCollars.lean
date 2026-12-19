module

public import Formal.LocalInputs
public import Formal.SmoothCompression

@[expose] public section
noncomputable section
open Set ContDiff

namespace Niu

/-- Locality of smoothness on the two open regions. This includes the
parameter boundary. The ambient values off the solid cylinder are prescribed. -/
theorem collar_glue {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P R : StripCyl → Y} (hp : ContDiffOn ℝ ∞ P solidCyl) (hr : ContDiff ℝ ∞ R)
    {r : ℝ} (hr' : r < 1)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Strip, r ≤ ‖z.2‖ → P (t,z) = R (t,z)) :
    ContDiffOn ℝ ∞ P (Icc 0 1 ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro q _
  by_cases h : ‖q.2.2‖ < 1
  · refine ⟨{p : StripCyl | ‖p.2.2‖ < 1},
      isOpen_lt continuous_snd.snd.norm continuous_const,h, hp.mono ?_⟩
    exact fun p hx => ⟨hx.1.1, (show ‖p.2.2‖ < 1 from hx.2).le⟩
  · refine ⟨{p : StripCyl | r < ‖p.2.2‖},
      isOpen_lt continuous_const continuous_snd.snd.norm,hr'.trans_le (le_of_not_gt h),
      hr.contDiffOn.congr ?_⟩
    exact fun _ hx => he _ hx.1.1 _ (le_of_lt hx.2)

theorem E6raw.collared {δ : ℕ → RS} (h : E6raw δ) (side : E3Side) : E6 δ :=
  fun n => side _ (h n)

end Niu
