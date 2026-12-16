module

public import Brunnian.Appendix.LocalGenerator

/-!
# The punctured chart of a codimension two pair

In the model of a locally flat chart, radial projection in the last two
coordinates is a homotopy inverse to the inclusion of the meridian. The
sign of the second coordinate below compensates for the direction of the
chosen generator of the coordinate circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open CategoryTheory Set Function Real ContinuousMap KnotUnits KnotUnits.Stereo Bing

abbrev Model (n : ℕ) := E n × ℝ × ℝ
abbrev Hollow (n : ℕ) := {x : Model n // x.2 ≠ 0}

namespace Hollow
variable {n : ℕ}

theorem radius_pos (x : Hollow n) : 0 < √(x.val.2.1^2 + x.val.2.2^2) := by
  apply Real.sqrt_pos_of_pos
  by_cases h : x.val.2.1 = 0
  · have q : x.val.2.2 ≠ 0 := fun p => x.property (Prod.ext h p)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero q)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

def radius (x : Hollow n) : ℝ := √(x.val.2.1^2 + x.val.2.2^2)

theorem continuous_radius : Continuous (radius (n := n)) := by
  unfold radius
  fun_prop

def core (n : ℕ) : C(CircleMap.S,Hollow n) := by
  refine ⟨fun z => ⟨(0,z.val 0,-z.val 1),?_⟩,?_⟩
  · change (z.val 0,-z.val 1) ≠ ((0:ℝ),0)
    intro h
    rw [Prod.mk.injEq,neg_eq_zero] at h
    have he := z.property.2
    rw [squareSum02,h.1,h.2] at he
    norm_num at he
  · apply Continuous.subtype_mk
    exact continuous_const.prodMk (((continuous_apply (0 : Fin 10)).comp
      continuous_subtype_val).prodMk (((continuous_apply (1 : Fin 10)).comp
      continuous_subtype_val).neg))

theorem turn (t : unitInterval) :
    (core n (CircleMap.tour t)).val = (0,cos (2*π*t.val),sin (2*π*t.val)) := by
  rw [CircleMap.tour_eq,← AddCircle.coe_neg, mul_comm t.val]
  change (0,(polar _).val 0,-(polar _).val 1) = _
  rw [polar_coe]
  change (0,cos (-(2*π*t.val)),-sin (-(2*π*t.val))) = _
  rw [cos_neg,sin_neg,neg_neg]

def project (n : ℕ) : C(Hollow n,CircleMap.S) := by
  refine ⟨fun x => ⟨pt (x.val.2.1 / radius x) (-x.val.2.2 / radius x) 0 0 0,
    pt_plane2 _ _,?_⟩,?_⟩
  · rw [squareSum02]
    change (x.val.2.1 / radius x)^2 + (-x.val.2.2 / radius x)^2 = 1
    have hp : radius x ≠ 0 := (radius_pos x).ne'
    rw [div_pow,div_pow,neg_sq,← add_div,div_eq_iff (pow_ne_zero 2 hp),one_mul]
    exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  · apply Continuous.subtype_mk
    have h : ∀ x : Hollow n, radius x ≠ 0 := fun x => (radius_pos x).ne'
    have u := continuous_radius (n := n)
    apply continuous_pi
    intro j
    simp only [pt]
    split_ifs <;> fun_prop (disch := exact h _)

theorem project_core (n : ℕ) : (project n).comp (core n) = ContinuousMap.id _ := by
  ext1 z
  have h : radius (core n z) = 1 := by
    change √(z.val 0 ^ 2 + (-z.val 1) ^ 2) = 1
    rw [neg_sq,← squareSum02,z.property.2,Real.sqrt_one]
  apply Subtype.ext
  change pt (z.val 0 / radius (core n z)) (- -z.val 1 / radius (core n z)) 0 0 0 = z.val
  rw [h,neg_neg,div_one,div_one]
  exact unpack2 z.property.1

def factor (t : unitInterval) (x : Hollow n) := (1 - t.val) / radius x + t.val

theorem factor_pos (t : unitInterval) (x : Hollow n) : 0 < factor t x := by
  rcases eq_or_lt_of_le t.property.1 with h|h
  · rw [factor,← h,sub_zero,add_zero]
    exact div_pos one_pos (radius_pos x)
  · exact add_pos_of_nonneg_of_pos
      (div_nonneg (sub_nonneg.mpr t.property.2) (radius_pos x).le) h

theorem core_project (n : ℕ) : ((core n).comp (project n)).Homotopic (ContinuousMap.id _) := by
  let H (t : unitInterval) (x : Hollow n) : Hollow n :=
    ⟨(t.val • x.val.1, factor t x • x.val.2),
      smul_ne_zero (factor_pos t x).ne' x.property⟩
  refine ⟨⟨⟨fun z => H z.1 z.2,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    have u := (continuous_radius (n := n)).comp (continuous_snd (X := unitInterval))
    have h : ∀ x : Hollow n, radius x ≠ 0 := fun x => (radius_pos x).ne'
    unfold factor
    fun_prop (disch := exact fun x => h x.2)
  · intro x
    apply Subtype.ext
    change ((0:ℝ) • x.val.1, factor 0 x • x.val.2) =
      (0,x.val.2.1 / radius x,-(-x.val.2.2 / radius x))
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [factor,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · intro x
    apply Subtype.ext
    change ((1:ℝ) • x.val.1, factor 1 x • x.val.2) = x.val
    simp [factor]

def coreEquiv (n : ℕ) : CircleMap.S ≃ₕ Hollow n :=
  ⟨core n, project n, by rw [project_core], core_project n⟩

theorem joined (x y : Hollow n) :
    Nonempty (FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y) := by
  let _ : PathConnectedSpace CircleMap.S := CircleMap.model.pc
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (coreEquiv n).symm
  let p := PathConnectedSpace.somePath (project n x) (project n y)
  let u : F.functor.obj (FundamentalGroupoid.mk x) ⟶ F.functor.obj (FundamentalGroupoid.mk y) :=
    Path.Homotopic.Quotient.mk p
  exact ⟨F.fullyFaithfulFunctor.preimageIso (asIso u)⟩

theorem cyclic (x : Hollow n) : Nonempty (Zed ≃* FundamentalGroup (Hollow n) x) := by
  let _ : PathConnectedSpace CircleMap.S := CircleMap.model.pc
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (coreEquiv n).symm
  obtain ⟨e,_⟩ := CircleMap.generator
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected CircleMap.start (project n x)
  let g : FundamentalGroup (Hollow n) x ≃* FundamentalGroup CircleMap.S (project n x) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
  exact ⟨(e.trans f).trans g.symm⟩

end Hollow
end Brunnian.Appendix
