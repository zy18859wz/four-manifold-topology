module

public import Brunnian.Branched.Power
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The smooth covering of the punctured normal plane

The ordinary map is proper on the whole Euclidean space. Its restriction
off the zero section has smooth local inverses by the complex inverse
function theorem. We count all preimages by translating the roots of
unity, and obtain the covering property by the closed map criterion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Complex Topology
open scoped ContDiff

variable {d : ℕ} {x y : V}

/-- Replace the complex coordinate without changing the Euclidean factor. -/
def replaceCoord (x : V) (z : ℂ) : V := fun j =>
  if j = 0 then z.re else if j = 1 then z.im else x j

@[simp] theorem coord_replace (x : V) (z : ℂ) :
    normalCoord (replaceCoord x z) = z := by
  apply Complex.ext <;> simp [normalCoord,replaceCoord]

@[simp] theorem replace_coord (x : V) : replaceCoord x (normalCoord x) = x := by
  funext j
  by_cases h : j = 0
  · simp [replaceCoord,h,normalCoord]
  by_cases k : j = 1 <;> simp [replaceCoord,h,k,normalCoord]

theorem replace_power (x : V) (d : ℕ) (z : ℂ) :
    replaceCoord (normalPower d x) z = replaceCoord x z := by
  funext j
  by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp [replaceCoord,normalPower,h₀,h₁]

theorem power_replace (x : V) (d : ℕ) (z : ℂ) :
    normalPower d (replaceCoord x z) = replaceCoord x (z ^ d) := by
  funext j
  simp only [normalPower,coord_replace]
  by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp [replaceCoord,h₀,h₁]

theorem smooth_replace {f : ℂ → ℂ} (h : ContDiffAt ℂ ∞ f (normalCoord x)) :
    ContDiffAt ℝ ∞ (fun y => replaceCoord y (f (normalCoord y))) x := by
  have he := (h.restrict_scalars ℝ).comp x coord_smooth.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  by_cases h₀ : j = 0
  · simp only [replaceCoord,h₀,ite_eq_left]
    exact reCLM.contDiff.contDiffAt.comp x he
  by_cases h₁ : j = 1
  · simp only [replaceCoord,ite_eq_right h₀,ite_eq_left h₁]
    exact imCLM.contDiff.contDiffAt.comp x he
  · simp only [replaceCoord,ite_eq_right h₀,ite_eq_right h₁]
    exact (contDiff_apply ℝ (fun _ => ℝ) j).contDiffAt

theorem punctured_open : IsOpen punctured :=
  isOpen_ne_fun coord_smooth.continuous continuous_const

theorem punctured_maps (d : ℕ) : MapsTo (normalPower d) punctured punctured := by
  intro x hx
  change normalCoord (normalPower d x) ≠ 0
  rw [coord_power]
  exact pow_ne_zero _ hx

theorem punctured_preimage (hd : d ≠ 0) : normalPower d ⁻¹' punctured = punctured := by
  ext x
  change normalCoord (normalPower d x) ≠ 0 ↔ normalCoord x ≠ 0
  rw [coord_power,ne_eq,pow_eq_zero_iff hd]

theorem power_local (hd : d ≠ 0) : LocalDiffOn (normalPower d) punctured punctured := by
  intro x hx
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h := (hasStrictDerivAt_pow d (normalCoord x)).hasStrictFDerivAt_equiv
    (mul_ne_zero hn (pow_ne_zero _ hx))
  let e := h.toOpenPartialHomeomorph _
  let U := normalCoord ⁻¹' e.source
  let W := normalCoord ⁻¹' e.target
  let f := fun y : V => replaceCoord y (e.symm (normalCoord y))
  have ho : IsOpen W := e.open_target.preimage coord_smooth.continuous
  have hm : MapsTo (normalPower d) (punctured ∩ U) (punctured ∩ W) := by
    intro z hz
    refine ⟨punctured_maps d hz.1,?_⟩
    change normalCoord (normalPower d z) ∈ e.target
    rw [coord_power]
    exact e.map_source hz.2
  have hr (z : V) (hz : z ∈ punctured ∩ W) :
      f z ∈ punctured ∩ U ∧ normalPower d (f z) = z := by
    have he : (e.symm (normalCoord z)) ^ d = normalCoord z := e.right_inv hz.2
    have hne : e.symm (normalCoord z) ≠ 0 := by
      intro he'
      rw [he',zero_pow hd] at he
      exact hz.1 he.symm
    unfold f
    simp only [power_replace,he,replace_coord,and_true]
    change normalCoord _ ≠ 0 ∧ normalCoord _ ∈ e.source
    rw [coord_replace]
    exact ⟨hne,e.map_target hz.2⟩
  refine ⟨U,W,e.open_source.preimage coord_smooth.continuous,ho,
    h.mem_toOpenPartialHomeomorph_source,⟨hm,.of_contDiff (power_smooth d),f,?_,?_⟩,
    fun z hz => ⟨f z,(hr z hz).1,(hr z hz).2⟩⟩
  · intro z hz
    have he : e.symm (normalCoord z ^ d) = normalCoord z := e.left_inv hz.2
    simp only [f,coord_power,he,replace_power,replace_coord]
  · intro z hz
    have ht := hm.image_subset hz
    refine ⟨punctured ∩ W,punctured_open.inter ho,ht,f,?_,fun _ _ => rfl⟩
    intro w hw
    have hw' : e.symm (normalCoord w) ≠ 0 := by
      intro he
      have he' : (e.symm (normalCoord w)) ^ d = normalCoord w := e.right_inv hw.2
      rw [he,zero_pow hd] at he'
      exact hw.1 he'.symm
    apply ContDiffAt.contDiffWithinAt
    apply smooth_replace (f := e.symm)
    exact e.contDiffAt_symm_deriv (mul_ne_zero hn (pow_ne_zero _ hw')) hw.2
      (hasDerivAt_pow d _) (contDiffAt_id.pow d)

theorem norm_coord_bound (x : V) : ‖normalCoord x‖ ≤ ‖x‖ + ‖x‖ := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 0)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 1)

theorem power_proper (hd : d ≠ 0) : IsProperMap (normalPower d) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(power_smooth d).continuous,?_⟩
  intro K hK
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage (power_smooth d).continuous,
      isBounded_iff_forall_norm_le.mpr ⟨max 1 (C+C),?_⟩⟩
  intro x hx
  have hc := hC _ hx
  have hcp : ‖normalCoord x‖ ^ d ≤ C+C := by
    rw [← norm_pow,← coord_power]
    exact (norm_coord_bound _).trans (add_le_add hc hc)
  have hcx : ‖normalCoord x‖ ≤ max 1 (C+C) := by
    rcases le_total ‖normalCoord x‖ 1 with h|h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h hd).trans hcp).trans (le_max_right _ _)
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left _ _))).mpr
  intro j
  by_cases h₀ : j = 0
  · rw [h₀,Real.norm_eq_abs]
    exact (abs_re_le_norm (normalCoord x)).trans hcx
  by_cases h₁ : j = 1
  · rw [h₁,Real.norm_eq_abs]
    exact (abs_im_le_norm (normalCoord x)).trans hcx
  rw [← tail_power d x j (by omega)]
  have hnonneg := (norm_nonneg _).trans hc
  exact ((norm_le_pi_norm _ _).trans hc).trans
    ((le_add_of_nonneg_right hnonneg).trans (le_max_right _ _))

/-- A nonzero complex fiber is a translate of the cyclic group of roots of unity. -/
theorem root_count (hd : d ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Nat.card {u : ℂ // u ^ d = z} = d := by
  let := (⟨hd⟩ : NeZero d)
  let w := z ^ (d⁻¹ : ℂ)
  have hw : w ^ d = z := cpow_nat_inv_pow _ hd
  have hn : w ≠ 0 := by
    intro h
    rw [h,zero_pow hd] at hw
    exact hz hw.symm
  let e : {u : ℂ // u ^ d = z} ≃ {u : ℂ // u ^ d = 1} := {
    toFun := fun u => ⟨u.val / w,by rw [div_pow,u.property,hw,div_self hz]⟩
    invFun := fun u => ⟨u.val * w,by rw [mul_pow,u.property,one_mul,hw]⟩
    left_inv := fun _ => Subtype.ext (div_mul_cancel₀ _ hn)
    right_inv := fun _ => Subtype.ext (mul_div_cancel_right₀ _ hn) }
  let t : rootsOfUnity d ℂ ≃ {u : ℂ // u ^ d = 1} :=
    (rootsOfUnityEquivNthRoots ℂ d).trans
      (Equiv.subtypeEquivRight (fun _ => Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hd)))
  exact (Nat.card_congr (e.trans t.symm)).trans (Complex.card_rootsOfUnity d)

def fiber_coord (x : V) (d : ℕ) :
    ↥(normalPower d ⁻¹' ({x} : Region)) ≃ {u : ℂ // u ^ d = normalCoord x} where
  toFun z := ⟨normalCoord z.val,by
    rw [← coord_power,show normalPower d z.val = x from z.property]⟩
  invFun z := ⟨replaceCoord x z.val,by
    change normalPower d (replaceCoord x z.val) = x
    rw [power_replace,z.property,replace_coord]⟩
  left_inv z := Subtype.ext (show replaceCoord x (normalCoord z.val) = z.val by
    exact (congrArg (fun y => replaceCoord y (normalCoord z.val))
      (show normalPower d z.val = x from z.property)).symm.trans
        ((replace_power _ _ _).trans (replace_coord _)))
  right_inv z := Subtype.ext (coord_replace x z.val)

theorem power_degree (hd : d ≠ 0) (hy : y ∈ punctured) :
    Nat.card ↥(normalPower d ⁻¹' ({y} : Region)) = d :=
  (Nat.card_congr (fiber_coord y d)).trans (root_count hd hy)

theorem power_isCoveringMapOn (hd : d ≠ 0) :
    IsCoveringMapOn (normalPower d) punctured := by
  apply (power_proper hd).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro z hz
    exact finite_coe_iff.mp (Nat.card_pos_iff.mp
      ((power_degree hd hz).symm ▸ Nat.pos_of_ne_zero hd)).2
  · rw [punctured_preimage hd,isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro z hz
    obtain ⟨U,W,hU,hW,hzU,e⟩ := power_local hd z hz
    exact ⟨punctured ∩ U,(punctured_open.inter hU).mem_nhds ⟨hz,hzU⟩,
      (punctured_open.inter hW).isOpenEmbedding_subtypeVal.comp e.homeo.isOpenEmbedding⟩

/-- The nonzero normal power map has exactly d sheets in every positive degree. -/
theorem normal_power_cover (hd : d ≠ 0) :
    SmoothCoverOn d (normalPower d) punctured punctured := by
  have h (y : V) (hy : y ∈ punctured) :
      Nat.card (FiberOn (normalPower d) punctured y) = d := by
    let e : FiberOn (normalPower d) punctured y ≃ ↥(normalPower d ⁻¹' ({y} : Region)) := {
      toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        rw [← punctured_preimage hd,mem_preimage,show normalPower d x.val = y from x.property]
        exact hy⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (power_degree hd hy)
  have hpos (y : V) (hy : y ∈ punctured) :
      Nonempty (FiberOn (normalPower d) punctured y) ∧ Finite (FiberOn (normalPower d) punctured y) :=
    Nat.card_pos_iff.mp ((h y hy).symm ▸ Nat.pos_of_ne_zero hd)
  refine ⟨punctured_maps d,?_,?_,power_local hd,fun y hy => ⟨(hpos y hy).2,h y hy⟩⟩
  · intro y hy
    obtain ⟨x⟩ := (hpos y hy).1
    exact ⟨x.val.val,x.val.property,x.property⟩
  · exact (power_isCoveringMapOn hd).isCoveringMap_restrictPreimage.comp_homeomorph
      (.setCongr (punctured_preimage hd).symm)

theorem complexSheets : ComplexSheets := fun _ hd => normal_power_cover (by omega)

end Brunnian.Branched
