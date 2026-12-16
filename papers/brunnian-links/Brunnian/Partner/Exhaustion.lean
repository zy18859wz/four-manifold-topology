module

public import Brunnian.Partner.Compatible
public import Brunnian.Partner.Union
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.LocallyClosed

/-! # Exhausting an interior by compatible parametrized handles -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

variable {A H : Four}

theorem compact_cover (io : OpenInteriors) (ca : A.Compact) : IsSigmaCompact (int4 A.pts) := by
  obtain ⟨U, hu, he⟩ := io (A := A) (X := A) id (.id _)
  rw [image_id] at he
  have hl : IsLocallyClosed (int4 A.pts) := by
    rw [he]
    exact ca.isClosed.isLocallyClosed.inter hu.isLocallyClosed
  let _ := hl.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

def scale (n : ℕ) : ℝ := n + 1

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_lt (n : ℕ) : scale n < scale (n+1) := by
  simp [scale]

theorem ratio_lt (n : ℕ) : scale n / scale (n+1) < 1 :=
  (div_lt_one (scale_pos _)).mpr (scale_lt n)

/-- The sequence includes the next compact set in the interior of the
new stage. Its parametrizations agree after rescaling. -/
theorem stages (std : HandleFacts) (io : OpenInteriors) (tube : TubeIsotopy)
    (glue : SmoothGluing) (ca : A.Compact) (model : H.pts = handle) (cof : CofinalHandles H A) :
    ∃ a : ℕ → Stage H A, NeighborhoodCover (fun n => (a n).map.f '' H.pts) (int4 A.pts) ∧
      ∀ n, EqOn ((a (n+1)).map.f ∘ dilate (scale n / scale (n+1))) (a n).map.f H.pts := by
  obtain ⟨C, hc, he⟩ := compact_cover io ca
  have sub (n : ℕ) : C n ⊆ int4 A.pts := (subset_iUnion C n).trans he.le
  obtain ⟨j, hj, bj, h0⟩ := cof (C 0) (hc 0) (sub 0)
  let a0 : Stage H A := ⟨j, hj, bj⟩
  choose next hsub hstep using fun (n : ℕ) (a : Stage H A) =>
    grow std tube glue model cof (div_pos (scale_pos n) (scale_pos (n+1)))
      (ratio_lt n) a (hc (n+1)) (sub (n+1))
  let a : ℕ → Stage H A := Nat.rec a0 next
  have h (n : ℕ) : C n ⊆ (a n).map.f '' int4 H.pts := by
    cases n with
    | zero => exact h0
    | succ m => exact hsub m (a m)
  refine ⟨a, ?_, fun n => hstep n (a n)⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (he.ge hx)
  obtain ⟨U, hu, he'⟩ := io (a n).map.f (a n).map.emb
  have hx' : x ∈ A.pts ∩ U := he'.le (h n hn)
  refine ⟨n, U, hu, hx'.2, ?_⟩
  exact (inter_subset_inter_left _ inside_subset).trans
    (he'.ge.trans (image_mono inside_subset))

def roundStage (n : ℕ) : Region := dilate (scale n) '' handle

theorem round_mono : Monotone roundStage := by
  apply monotone_nat_of_le_succ
  intro n x hx
  obtain ⟨hc, hr⟩ := (ball_iff (scale_pos n)).mp hx
  exact (ball_iff (scale_pos (n+1))).mpr ⟨hc, hr.trans (scale_lt n).le⟩

theorem round_subset (n : ℕ) : roundStage n ⊆ cylinder :=
  fun _ hx => ((ball_iff (scale_pos n)).mp hx).1

theorem round_cover : NeighborhoodCover roundStage cylinder := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (rad x)
  have h : rad x < scale n := hn.trans (lt_add_one _)
  refine ⟨n, {y | rad y < scale n}, isOpen_lt continuous_rad continuous_const, h, ?_⟩
  intro y hy
  exact (ball_iff (scale_pos n)).mpr ⟨hy.1, le_of_lt hy.2⟩

theorem round_chart (n : ℕ) : IsDiff (dilate (scale n)⁻¹) (roundStage n) handle := by
  have hp := scale_pos n
  have h : MapsTo (dilate (scale n)⁻¹) (roundStage n) handle := by
    rintro _ ⟨x, hx, rfl⟩
    rw [inv_dilate hp.ne']; exact hx
  exact ⟨fiberBall_emb (inv_ne_zero hp.ne') h,
    fun x hx => ⟨_, mem_image_of_mem _ hx, inv_dilate hp.ne' x⟩⟩

theorem standard_of_cofinal (std : HandleFacts) (io : OpenInteriors) (tube : TubeIsotopy)
    (glue : SmoothGluing) (ca : A.Compact) (model : H.pts = handle) (cof : CofinalHandles H A) :
    Diffeomorphic (int4 A.pts) cylinder := by
  obtain ⟨a, cov, hstep⟩ := stages std io tube glue ca model cof
  let f : ℕ → V → V := fun n => (a n).map.f ∘ dilate (scale n)⁻¹
  have hf (n : ℕ) : IsDiff (f n) (roundStage n) ((a n).map.f '' H.pts) := by
    have hc : IsDiff (dilate (scale n)⁻¹) (roundStage n) H.pts := by
      rw [model]; exact round_chart n
    exact (a n).map.emb.onto_image.comp hc
  apply Diffeomorphic.symm
  apply union_diffeomorphic round_mono round_subset (fun n => (a n).interior.image_subset)
    round_cover cov hf
  intro n
  rintro _ ⟨x, hx, rfl⟩
  have eq : dilate (scale (n+1))⁻¹ ∘ dilate (scale n) = dilate (scale n / scale (n+1)) := by
    rw [dilate_comp, div_eq_mul_inv, mul_comm]
  change (a (n+1)).map.f ((dilate (scale (n+1))⁻¹ ∘ dilate (scale n)) x) =
    (a n).map.f (dilate (scale n)⁻¹ (dilate (scale n) x))
  rw [eq, inv_dilate (scale_pos n).ne']
  exact hstep n (model.ge hx)

end Brunnian.Partner

