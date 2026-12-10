import EmbeddedSurfaces.Geometry.SeedComplement
import EmbeddedSurfaces.Geometry.RimMeridian

/-! A small transverse circle in the adapted coordinates (level, fourth height).
Its parameterization induces an isomorphism in the actual round complement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.Meridian
open Set Function OAI.AlgebraicTopology.VanKampen RimIncidence
variable {g : ℕ}

private def normal (x : Complement.Affine g) : ℂ := ⟨level g x.val.1,x.val.2⟩
private theorem ne (x : Complement.Affine g) : normal x ≠ 0 := by
  intro h
  exact x.property.elim (fun a => a (congrArg Complex.re h)) (fun a => a (congrArg Complex.im h))
private theorem normal_cont : Continuous (normal (g := g)) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp (((level_smooth g).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val))

private def asShell (g : ℕ) : C(Complement.Affine g,RimShell.Shell (-1)) :=
  ⟨fun x => ⟨((0:ℝ),normal x),ne x,(neg_lt_zero.mpr zero_lt_one).trans_le (norm_nonneg _)⟩,
    (continuous_const.prodMk (normal_cont (g := g))).subtype_mk _⟩

def angle (g : ℕ) := (RimShell.direction (-1)).comp (asShell g)

variable (s : surface g)
private abbrev frame := adaptedAt g s
private abbrev coord := ((frame s).e s.val).1

private theorem width_exists : ∃ d : ℝ, 0 < d ∧ ∀ z : Circle,
    (coord s,d*(z:ℂ).re) ∈ (frame s).e.target := by
  let e := (frame s).e
  have hc : (coord s,(0:ℝ)) ∈ e.target := by
    have h := e.map_source (in_adaptedAt g s)
    have h0 : (e s.val).2 = 0 := ((frame s).last _).trans s.property
    simpa [← h0] using h
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_target _ hc
  refine ⟨r/2,half_pos hr,fun z => hsub ?_⟩
  have hb : |(z:ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq z.norm_coe
  simp only [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_lt_iff,
    abs_mul,abs_of_pos (half_pos hr)]
  exact ⟨hr,by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hb)]⟩

private def width := (width_exists s).choose
private theorem width_pos : 0 < width s := (width_exists s).choose_spec.1
private theorem in_target (z : Circle) : (coord s,width s*(z:ℂ).re) ∈ (frame s).e.target := (width_exists s).choose_spec.2 z

private def point (z : Circle) : Space := (frame s).e.symm (coord s,width s*(z:ℂ).re)
private theorem point_level (z : Circle) : level g (point s z) = width s*(z:ℂ).re := by
  rw [← (frame s).last]
  exact congrArg Prod.snd ((frame s).e.right_inv (in_target s z))

/-- In the normal coordinates this is literally radius times (Re z, Im z). -/
def smallCircle : C(Circle,Complement.Affine g) :=
  ⟨fun z => ⟨(point s z,width s*(z:ℂ).im), by
    change level g (point s z) ≠ 0 ∨ width s*(z:ℂ).im ≠ 0
    rw [point_level]
    by_contra! h
    exact z.coe_ne_zero (Complex.ext ((mul_eq_zero.mp h.1).resolve_left (width_pos s).ne')
      ((mul_eq_zero.mp h.2).resolve_left (width_pos s).ne'))⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (frame s).e.symm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))) (in_target s)
    · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)⟩

theorem reads_angle : (angle (g := g)).comp (smallCircle s) = ContinuousMap.id Circle := by
  apply ContinuousMap.ext; intro z; apply Circle.ext
  change ‖normal (smallCircle s z)‖⁻¹ • normal (smallCircle s z) = (z:ℂ)
  have h : normal (smallCircle s z) = width s • (z:ℂ) :=
    by
      apply Complex.ext
      · simpa only [normal, smallCircle, ContinuousMap.coe_mk, Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using point_level s z
      · simp [normal,smallCircle,Complex.real_smul]
  rw [h]
  simp [norm_smul,Real.norm_eq_abs,abs_of_pos (width_pos s),smul_smul,(width_pos s).ne']

theorem injective_of_cyclic {G : Type*} [Group G] [IsCyclic G] (a : G →* Zc)
    (onto : Surjective a) : Injective a := by
  obtain ⟨u,hu⟩ := exists_zpow_surjective G
  obtain ⟨v,hv⟩ := onto (.ofAdd 1)
  obtain ⟨k,rfl⟩ := hu v
  have hu' : (a u).toAdd ≠ 0 := by
    intro h
    have hh := congrArg Multiplicative.toAdd hv
    simpa [map_zpow,h] using hh
  apply (injective_iff_map_eq_one a).2
  intro x hx
  obtain ⟨j,rfl⟩ := hu x
  have hj := congrArg Multiplicative.toAdd hx
  have hmul : j * (a u).toAdd = 0 := by simpa [map_zpow] using hj
  change u ^ j = 1
  rw [(mul_eq_zero.mp hmul).resolve_right hu',zpow_zero]

theorem affine_cyclic (x : Complement.Affine g) : IsCyclic (Loops _ x) := by
  let P := Complement.diagram g
  let e := Based.equivalence (Homeomorph.refl (Complement.Affine g))
    (p := P.basepoint) (q := x) (.mk (PathConnectedSpace.somePath _ _))
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace (Equatorial.upper _))
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace (Equatorial.lower _))
  exact isCyclic_of_surjective ((DoubleOverlap.equivalence P).symm.trans e) ((DoubleOverlap.equivalence P).symm.trans e).surjective

/-- A transverse circle through each point of the parameter surface supplies
the generator by its oriented parameter, independent of a graph generator. -/
def affineEquiv (z : Circle) : Loops Circle z ≃* Loops _ (smallCircle s z) := by
  let k := smallCircle s
  let a := angle (g := g)
  let x := k z
  let b := (winding (a x)).toMonoidHom.comp (onLoops a x)
  have hcomp : Bijective (onLoops (a.comp k) z) := by
    change Bijective (onLoops ((angle (g := g)).comp (smallCircle s)) z)
    rw [reads_angle]
    exact (loopEquiv (Homeomorph.refl Circle).toHomotopyEquiv z).bijective
  have heq : (onLoops (a.comp k) z) = (onLoops a x).comp (onLoops k z) := MonoidHom.ext (onLoops_comp _ _ _)
  rw [heq] at hcomp
  haveI := affine_cyclic x
  have hb : Surjective b := (winding _).surjective.comp (Surjective.of_comp hcomp.2)
  have hi : Injective (onLoops a x) := fun _ _ h => (injective_of_cyclic b hb) (congrArg (winding (a x)) h)
  exact MulEquiv.ofBijective _ ((Bijective.of_comp_iff' ⟨hi,Surjective.of_comp hcomp.2⟩ _).mp hcomp)

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

def roundCircle := (Complement.toRound g p L).comp (smallCircle s)

def roundEquiv (z : Circle) : Loops Circle z ≃* Loops _ (roundCircle s p L z) :=
  (affineEquiv s z).trans (Complement.inclusionEquiv g p L _)

theorem round_apply (z : Circle) (x : Loops Circle z) :
    roundEquiv s p L z x = onLoops (roundCircle s p L) z x := by
  change Complement.inclusionEquiv g p L _ (onLoops (smallCircle s) z x) = _
  rw [Complement.inclusion_apply]
  exact (onLoops_comp ..).symm

/-- The chart meridian with level first and fourth height second has value +1. -/
def signed : Loops _ (roundCircle s p L 1) ≃* Zc := (roundEquiv s p L 1).symm.trans (winding 1)

theorem signed_meridian : signed s p L (meridian (roundCircle s p L) 1) = .ofAdd 1 := by
  unfold meridian
  rw [← round_apply]
  simp [signed]

end EmbeddedSurfaces.Geometry.Seed.Meridian
