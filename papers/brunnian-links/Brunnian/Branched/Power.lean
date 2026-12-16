module

public import Brunnian.Branched.Glue
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex powers in the normal plane

The analytic covering input concerns only the product of the nonzero
complex plane and a Euclidean factor. Smoothness at the zero section and
all restrictions to the product pieces and their faces are checked here.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Complex
open scoped ContDiff

variable {d : ℕ} {x : V}

def punctured : Region := {x | normalCoord x ≠ 0}

/-- The classical product covering (z,w) ↦ (z^d,w) over ℂˣ × ℝ⁸. -/
def ComplexSheets : Prop :=
  ∀ d : ℕ, 2 ≤ d → SmoothCoverOn d (normalPower d) punctured punctured

theorem coord_smooth : ContDiff ℝ ∞ normalCoord := by
  have h (j : Fin 10) : ContDiff ℝ ∞ (fun x : V => (x j : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) j)
  have he : normalCoord = fun x : V => (x 0 : ℂ) + (x 1 : ℂ) * I :=
    funext fun _ => (re_add_im (normalCoord _)).symm
  rw [he]
  exact (h 0).add ((h 1).mul contDiff_const)

theorem power_smooth (d : ℕ) : ContDiff ℝ ∞ (normalPower d) := by
  have h : ContDiff ℝ ∞ (fun x => normalCoord x ^ d) := coord_smooth.pow d
  apply contDiff_pi.mpr
  intro j
  by_cases h₀ : j = 0
  · simp only [normalPower,h₀,ite_eq_left]
    exact reCLM.contDiff.comp h
  by_cases h₁ : j = 1
  · simp only [normalPower,ite_eq_right h₀,ite_eq_left h₁]
    exact imCLM.contDiff.comp h
  · simp only [normalPower,ite_eq_right h₀,ite_eq_right h₁]
    exact contDiff_apply ℝ (fun _ => ℝ) j

@[simp] theorem coord_power (d : ℕ) (x : V) :
    normalCoord (normalPower d x) = normalCoord x ^ d := by
  apply Complex.ext <;> simp [normalCoord,normalPower]

theorem tail_power (d : ℕ) (x : V) (j : Fin 10) (hj : 2 ≤ j.val) :
    normalPower d x j = x j := by
  have h₀ : j ≠ 0 := by omega
  have h₁ : j ≠ 1 := by omega
  simp [normalPower,h₀,h₁]

theorem plane_power (d : ℕ) (x : V) : normalPower d x ∈ plane 5 ↔ x ∈ plane 5 := by
  change (∀ j : Fin 10, 5 ≤ j.val → normalPower d x j = 0) ↔ _
  exact ⟨fun h j hj => (tail_power _ _ _ (by omega : 2 ≤ j.val)).symm.trans (h j hj),
    fun h j hj => (tail_power _ _ _ (by omega : 2 ≤ j.val)).trans (h j hj)⟩

theorem square_normal (x : V) : squareSum 0 2 x = normSq (normalCoord x) := by
  simp [squareSum,Fin.sum_univ_succ,normSq_apply,normalCoord,sq]

theorem square_tail (d : ℕ) (x : V) : squareSum 2 5 (normalPower d x) = squareSum 2 5 x := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · next h => rw [tail_power _ _ _ h.1]
  · rfl

theorem power_handle (hd : d ≠ 0) : normalPower d x ∈ handle ↔ x ∈ handle := by
  simp only [handle,mem_ofPred,plane_power,square_normal,coord_power,map_pow,
    pow_eq_one_iff_of_nonneg (normSq_nonneg _) hd,square_tail]

theorem power_seam (hd : d ≠ 0) : normalPower d x ∈ seam ↔ x ∈ seam := by
  simp only [seam,mem_ofPred,plane_power,square_normal,coord_power,map_pow,
    pow_eq_one_iff_of_nonneg (normSq_nonneg _) hd,square_tail]

theorem power_cap (hd : d ≠ 0) : normalPower d x ∈ cap ↔ x ∈ cap := by
  simp only [cap,mem_ofPred,plane_power,square_normal,coord_power,map_pow,
    pow_le_one_iff_of_nonneg (normSq_nonneg _) hd,square_tail]

theorem belt_coord : x ∈ belt ↔ x ∈ cap ∧ normalCoord x = 0 := by
  simp only [belt,mem_ofPred,Complex.ext_iff,normalCoord,zero_re,zero_im]

theorem power_belt (hd : d ≠ 0) : normalPower d x ∈ belt ↔ x ∈ belt := by
  rw [belt_coord,power_cap hd,coord_power,pow_eq_zero_iff hd,belt_coord]

theorem fixes_belt (hd : d ≠ 0) : EqOn (normalPower d) id belt := by
  intro z hz
  obtain ⟨_,he⟩ := belt_coord.mp hz
  funext j
  simp only [normalPower,he,zero_pow hd,zero_re,zero_im,id_eq]
  split
  · next h => rw [h,hz.2.1]
  split
  · next h => rw [h,hz.2.2]
  · rfl

theorem handle_subset : handle ⊆ punctured := by
  intro z hz
  have h := hz.2.1
  rw [square_normal] at h
  intro he
  rw [he,normSq_zero] at h
  exact zero_ne_one h

theorem cap_subset : cap \ belt ⊆ punctured :=
  fun _ hx => fun h => hx.2 (belt_coord.mpr ⟨hx.1,h⟩)

theorem power_int {H : Region} (hface : bd4 H = seam) (hd : d ≠ 0)
    (hm : MapsTo (normalPower d) H H) (hx : x ∈ H) :
    normalPower d x ∈ int4 H ↔ x ∈ int4 H := by
  have h : normalPower d x ∈ bd4 H ↔ x ∈ bd4 H := by rw [hface]; exact power_seam hd
  simpa only [edge,mem_sdiff,hm hx,hx,true_and,not_iff_not] using h

theorem handle_cover (C : ComplexSheets) (hd : 2 ≤ d) :
    SmoothCoverOn d (normalPower d) handle handle :=
  (C d hd).pullback handle_subset handle_subset (fun _ _ => power_handle (by omega))

theorem seam_cover (C : ComplexSheets) (hd : 2 ≤ d) :
    SmoothCoverOn d (normalPower d) seam seam :=
  (handle_cover C hd).pullback Basis.seam_handle Basis.seam_handle
    (fun _ _ => power_seam (by omega))

theorem cap_cover (C : ComplexSheets) (hd : 2 ≤ d) :
    SmoothCoverOn d (normalPower d) (cap \ belt) (cap \ belt) := by
  have hn : d ≠ 0 := by omega
  exact (C d hd).pullback cap_subset cap_subset (fun _ _ =>
    and_congr (power_cap hn) (power_belt hn).not)

theorem cap_piece (C : ComplexSheets) (S : Basis.Shapes) (hd : 2 ≤ d) :
    PieceMap cap belt (normalPower d) := by
  have hn : d ≠ 0 := by omega
  have hm : MapsTo (normalPower d) cap cap := fun _ h => (power_cap hn).mpr h
  exact ⟨.of_contDiff (power_smooth d),hm,fun _ => power_int S.capFace hn hm,
    fun _ _ => power_belt hn,(cap_cover C hd).localDiff⟩

theorem handle_piece (C : ComplexSheets) (S : Basis.Shapes) (hd : 2 ≤ d) :
    PieceMap handle ∅ (normalPower d) := by
  have hm := (handle_cover C hd).maps
  refine ⟨.of_contDiff (power_smooth d),hm,
    fun _ => power_int S.handleFace (by omega) hm,fun _ _ => Iff.rfl,?_⟩
  simpa using (handle_cover C hd).localDiff

end Brunnian.Branched
