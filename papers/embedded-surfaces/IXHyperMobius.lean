import IXHyperProjective

/-! The two conjugacy possibilities in discrete faithful rigidity on the concrete
upper-half-space matrix action. Complex conjugation reflects the second real coordinate. -/
noncomputable section
open Function Set Topology MeasureTheory Matrix
open scoped MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
namespace Mobius
abbrev SL := SL(2,ℂ)
abbrev PSL := PSL(2,ℂ)
abbrev proj := QuotientGroup.mk' (Subgroup.center SL)
def barSL : SL ≃* SL := Matrix.SpecialLinearGroup.mapEquiv (Fin 2) Complex.conjAe.toRingEquiv
def bar : PSL ≃* PSL := QuotientGroup.congr _ _ barSL (Subgroup.map_center_eq _)

private def flipFun (p : Upper) : Upper :=
  ⟨fun i=> if i=1 then -p.val i else p.val i,by simpa using p.property⟩

private theorem continuous_flip : Continuous flipFun := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have coord : Continuous fun p : Upper=>p.val i := (continuous_apply i).comp continuous_subtype_val
  by_cases eqn : i=1
  · simpa only [eqn,ite_true,Pi.neg_def] using coord.neg
  · simpa only [eqn,ite_false] using coord

def reflection : Upper ≃ₜ Upper where
  toFun := flipFun
  invFun := flipFun
  left_inv p := by apply Subtype.ext; funext i; by_cases h:i=1 <;> simp [flipFun,h]
  right_inv p := by apply Subtype.ext; funext i; by_cases h:i=1 <;> simp [flipFun,h]
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

@[simp] theorem reflection_z (p : Upper) : (reflection p).val 2=p.val 2 := rfl

theorem reflection_distance (p q : Upper) : coshDistance (reflection p) (reflection q) = coshDistance p q := by
  simp [coshDistance,Fin.sum_univ_three,reflection,flipFun]
  ring

def horizontal (p : Upper) : ℂ := ⟨p.val 0,p.val 1⟩

@[simp] theorem reflection_xy (p : Upper) : horizontal (reflection p)=conj (horizontal p) := rfl

private theorem ext_height {p q : Upper} (h : horizontal p=horizontal q) (z : p.val 2=q.val 2) : p=q := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h
  · exact z

def denominator (a : SL) (p : Upper) : ℝ :=
  Complex.normSq (a 1 0 * horizontal p + a 1 1) + Complex.normSq (a 1 0) * (p.val 2)^2

def numerator (a : SL) (p : Upper) : ℂ :=
  (a 0 0 * horizontal p + a 0 1) * conj (a 1 0 * horizontal p + a 1 1) +
    a 0 0 * conj (a 1 0) * (p.val 2 : ℂ)^2

private theorem denominator_pos (a : SL) (p : Upper) : 0<denominator a p := by
  have b : a 1 0≠0 ∨ a 1 1≠0 := by
    by_contra! h
    have d:=a.property
    change a.val.det=1 at d
    rw [det_fin_two,h.1,h.2] at d
    norm_num at d
  by_cases z:a 1 0=0
  · have d:=b.resolve_left (not_not_intro z)
    simpa [denominator,z] using (Complex.normSq_pos.mpr d)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos (Complex.normSq_pos.mpr z) (sq_pos_of_pos p.property))

/-- Standard projective linear identification, with the Poincaré extension specified on every matrix. -/
structure MatrixAction where
  act : PSL →* (Upper ≃ₜ Upper)
  faithful : Injective act
  onto : range act = {u | (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧ IsPositive u}
  xy : ∀ a : SL,∀ p : Upper,horizontal (act (proj a) p)=numerator a p / (denominator a p : ℂ)
  height : ∀ a : SL,∀ p : Upper,(act (proj a) p).val 2=p.val 2/denominator a p

variable (M : MatrixAction)

private theorem continuous_eval (p : Upper) : Continuous fun a => M.act a p := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center SL)).continuous_iff.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  have entry (i j : Fin 2) : Continuous fun a : SL=>a i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have row (i : Fin 2) : Continuous fun a : SL=>a i 0 * horizontal p + a i 1 :=
    ((entry i 0).mul continuous_const).add (entry i 1)
  have d : Continuous fun a=>denominator a p :=
    (Complex.continuous_normSq.comp (row 1)).add ((Complex.continuous_normSq.comp (entry 1 0)).mul continuous_const)
  have n : Continuous fun a=>numerator a p :=
    ((row 0).mul (Complex.continuous_conj.comp (row 1))).add
      (((entry 0 0).mul (Complex.continuous_conj.comp (entry 1 0))).mul continuous_const)
  have xy : Continuous fun a : SL=>horizontal (M.act (proj a) p) := by
    simp_rw [M.xy]
    exact n.div (Complex.continuous_ofReal.comp d) (fun a => by exact_mod_cast (denominator_pos a p).ne')
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp xy
  · exact Complex.continuous_im.comp xy
  · change Continuous fun a : SL => (M.act (proj a) p).val 2
    simp_rw [M.height]
    exact continuous_const.div d (fun a=>(denominator_pos a p).ne')

def chart : ProjectiveChart := ⟨M.act,M.faithful,M.onto,continuous_eval M⟩

private theorem entry_bar (a : SL) (i j : Fin 2) : barSL a i j=conj (a i j) := rfl

private theorem bar_den (a : SL) (p : Upper) :
    denominator (barSL a) (reflection p)=denominator a p := by
  simp [denominator,entry_bar,←map_mul,←map_add]

private theorem bar_num (a : SL) (p : Upper) :
    numerator (barSL a) (reflection p)=conj (numerator a p) := by
  simp [numerator,entry_bar]

/-- Algebraic complex conjugation of the projective matrices is conjugation by the explicit
orientation-reversing isometry on points of the upper half-space. -/
theorem conjugate_action (a : PSL) (p : Upper) :
    reflection (M.act a p) = M.act (bar a) (reflection p) := by
  obtain ⟨m,rfl⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL) a
  change reflection (M.act (proj m) p) = M.act (proj (barSL m)) (reflection p)
  apply ext_height
  · simp only [reflection_xy,M.xy,bar_den,bar_num,map_div₀,Complex.conj_ofReal]
  · simp only [reflection_z,M.height,bar_den]

/-- The ordinary asymmetric matrix subgroup theorem: the representation is inner or
complex-conjugate inner. Its image is only assumed discrete. -/
def ProjectiveRigidity : Prop := ∀ Γ Δ : Subgroup PSL, DiscreteTopology Γ → DiscreteTopology Δ →
    (chart M).finiteDomain Γ → ∀ e : Γ ≃* Δ, ∃ k : PSL,
    (∀ g : Γ,(e g).val=k*g.val*k⁻¹) ∨ (∀ g : Γ,(e g).val=k*bar g.val*k⁻¹)

theorem discrete_rigidity (r : ProjectiveRigidity M) : DiscreteRigidity := by
  apply (chart M).rigidity
  intro Γ Δ dΓ dΔ finite e
  obtain ⟨k,ek⟩:=r _ _ dΓ dΔ finite e
  have km : ∀ p q,coshDistance (M.act k p) (M.act k q)=coshDistance p q :=
    (show M.act k∈{u | (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧ IsPositive u} from
      M.onto ▸ mem_range_self k).1
  have cancel (a : PSL) (p : Upper) : M.act (k*a*k⁻¹) (M.act k p) = M.act k (M.act a p) := by
    change (M.act (k*a*k⁻¹) * M.act k) p = (M.act k * M.act a) p
    rw [←map_mul,inv_mul_cancel_right,map_mul]
  rcases ek with h|h
  · exact ⟨M.act k,km,fun g p=>by change M.act k (M.act g.val p)=M.act (e g).val (M.act k p); rw [h,cancel]⟩
  · refine ⟨reflection.trans (M.act k),fun p q=>(km _ _).trans (reflection_distance _ _),fun g p=>?_⟩
    change M.act k (reflection (M.act g.val p))=M.act (e g).val (M.act k (reflection p))
    rw [h,cancel,conjugate_action]
end Mobius
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.conjugate_action
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.discrete_rigidity
