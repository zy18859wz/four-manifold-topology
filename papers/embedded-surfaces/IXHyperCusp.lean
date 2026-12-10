import VIIITruncatedCusp
import IXHyperVolume

/-! Rank-two parabolic translations in logarithmic height coordinates and the full
torus cover of a horoball cusp. -/
noncomputable section
open Function Set Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
namespace Horoball
open Rim.OrientedCap.TorusLevels
abbrev Plane := ℝ × ℝ
abbrev Cylinder := Torus × ℝ
abbrev HalfCylinder := Torus × ℝ≥0

private def fromLog (p : Plane × ℝ) : Upper := ⟨![p.1.1,p.1.2,Real.exp p.2],by
  change 0<Real.exp _; positivity⟩

/-- Cartesian horizontal coordinates and the logarithm of physical height. -/
def logarithmic : Upper ≃ₜ Plane × ℝ where
  toFun p := ((p.val 0,p.val 1),Real.log (p.val 2))
  invFun := fromLog
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact Real.exp_log p.property
  right_inv p := by ext <;> first | rfl | exact Real.log_exp _
  continuous_toFun := by
    have e (i : Fin 3) : Continuous fun p : Upper=>p.val i := (continuous_apply i).comp continuous_subtype_val
    exact ((e 0).prodMk (e 1)).prodMk ((e 2).log (fun p=>p.property.ne'))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact Real.continuous_exp.comp continuous_snd

def phase (t : ℝ) : Circle := AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1:ℝ))
def coordinates (u : Upper ≃ₜ Upper) (b : Plane ≃L[ℝ] Plane) : Upper ≃ₜ Plane × ℝ :=
  (u.trans logarithmic).trans (b.toHomeomorph.prodCongr (Homeomorph.refl _))
def wrap : Plane × ℝ → Cylinder := Prod.map (Prod.map phase phase) id

private theorem phase_open : IsOpenQuotientMap phase :=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk

private theorem wrap_open : IsOpenQuotientMap wrap :=
  (phase_open.prodMap phase_open).prodMap IsOpenQuotientMap.id

private theorem phase_eq (x y : ℝ) : phase x=phase y ↔ ∃ n : ℤ,x=y+n := by
  unfold phase
  rw [(AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).injective.eq_iff,←sub_eq_zero,←AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one]
  exact exists_congr fun n=>by constructor <;> intro h <;> linarith

variable {G : Type} [Group G] (A : Lattice G)
structure Translations (H : Subgroup G) where
  move : Upper ≃ₜ Upper
  isometry : ∀ p q,coshDistance (move p) (move q)=coshDistance p q
  basis : Plane ≃L[ℝ] Plane
  periods : H ≃* Multiplicative (ℤ × ℤ)
  translate : ∀ h : H,∀ p : Upper,
    let c := coordinates move basis
    c (A.rho h.val p)=(((c p).1.1 + (periods h).toAdd.1,(c p).1.2 + (periods h).toAdd.2),(c p).2)

namespace Translations
variable {A} {H : Subgroup G} (T : Translations A H)

def coord := coordinates T.move T.basis
def param : Upper → Cylinder := wrap ∘ T.coord

theorem param_open : IsOpenQuotientMap T.param := wrap_open.comp T.coord.isOpenQuotientMap

theorem fiber (p q : Upper) : T.param p=T.param q ↔ ∃ h : H, A.rho h.val q=p := by
  change ((phase (T.coord p).1.1,phase (T.coord p).1.2),(T.coord p).2) =
    ((phase (T.coord q).1.1,phase (T.coord q).1.2),(T.coord q).2) ↔ _
  simp only [Prod.mk.injEq,phase_eq]
  constructor
  · rintro ⟨⟨⟨n,hn⟩,⟨m,hm⟩⟩,z⟩
    let h:=T.periods.symm (.ofAdd (n,m))
    refine ⟨h,T.coord.injective ?_⟩
    change coordinates _ _ (A.rho h.val q)=T.coord p
    rw [T.translate]
    change (((T.coord q).1.1 + (T.periods h).toAdd.1,(T.coord q).1.2 + (T.periods h).toAdd.2),(T.coord q).2)=_
    simp only [h,T.periods.apply_symm_apply]
    exact Prod.ext (Prod.ext hn.symm hm.symm) z.symm
  · rintro ⟨h,rfl⟩
    have eqn : T.coord (A.rho h.val q)=_ := T.translate h q
    have hz:=congrArg (fun t : Plane × ℝ=>t.2) eqn
    exact ⟨⟨⟨_,congrArg (fun t : Plane × ℝ=>t.1.1) eqn⟩,⟨_,congrArg (fun t : Plane × ℝ=>t.1.2) eqn⟩⟩,
      hz⟩

private def descend : Orbit (A.rho.comp H.subtype) → Cylinder :=
  Quotient.lift T.param (fun p q e => (T.fiber p q).2 e)

private theorem descend_bijective : Bijective T.descend := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ p =>
      induction b using Quotient.inductionOn with | _ q =>
        intro eqn; exact Quotient.sound ((T.fiber p q).1 eqn)
  · intro y
    obtain ⟨x,h⟩:=T.param_open.surjective y
    exact ⟨project _ x,h⟩

/-- The orbit space of the full translation group is the torus times the entire real line. -/
def cover : Cylinder ≃ₜ Orbit (A.rho.comp H.subtype) :=
  (Equiv.ofBijective T.descend T.descend_bijective |>.toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ T.param_open.continuous) (by
      intro s hs
      have eqn : T.descend '' s = T.param '' (project (A.rho.comp H.subtype) ⁻¹' s) := by
        ext y
        constructor
        · rintro ⟨v,vs,rfl⟩; induction v using Quotient.inductionOn with | _ p => exact ⟨p,vs,rfl⟩
        · rintro ⟨p,ps,rfl⟩; exact ⟨project _ p,ps,rfl⟩
      rw [show ⇑(Equiv.ofBijective T.descend T.descend_bijective)=T.descend from rfl,eqn]
      exact T.param_open.isOpenMap _ (hs.preimage continuous_quot_mk))).symm

@[simp] theorem cover_param (p : Upper) : T.cover (T.param p)=project (A.rho.comp H.subtype) p :=
  T.cover.apply_symm_apply (project _ p)

def region : Set Upper := {p | 0 ≤ (T.coord p).2}
theorem region_closed : IsClosed T.region := isClosed_le continuous_const (continuous_snd.comp T.coord.continuous)
end Translations
end Horoball
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.Translations.fiber
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.Translations.cover
