import IXHyperCuspEmbedding

/-! Moving to twice the height of a precisely invariant open horoball gives closed
horoballs whose distinct translates are locally finite, without a separate end hypothesis. -/
noncomputable section
open Function Set Topology Filter
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball

private def scale (r : ℝ) (hr : 0<r) (p : Upper) : Upper := ⟨r • p.val,mul_pos hr p.property⟩
private def halve : Upper ≃ₜ Upper where
  toFun := scale (1/2) (by norm_num)
  invFun := scale 2 (by norm_num)
  left_inv x := by apply Subtype.ext; simp [scale,smul_smul]
  right_inv x := by apply Subtype.ext; simp [scale,smul_smul]
  continuous_toFun := ((continuous_const (y := (1/2:ℝ))).smul (continuous_subtype_val (p := fun x : Fin 3→ℝ => 0<x 2))).subtype_mk _
  continuous_invFun := ((continuous_const (y := (2:ℝ))).smul (continuous_subtype_val (p := fun x : Fin 3→ℝ => 0<x 2))).subtype_mk _

private theorem halve_metric (p q : Upper) : coshDistance (halve p) (halve q)=coshDistance p q := by
  have coord (x : Upper) (i : Fin 3) : (halve x).val i = (1/2)*x.val i := rfl
  simp only [coshDistance,Fin.sum_univ_three,coord]
  field_simp [p.property.ne',q.property.ne'] <;> ring

private def doublePlane : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.smulOfUnit (M:=Plane) (Units.mk0 (2:ℝ) (by norm_num))).toContinuousLinearEquiv
private theorem dbl (p : Plane) : doublePlane p=(2:ℝ) • p := rfl

variable {G : Type} [Group G] {A : Lattice G} {H : Subgroup G}
namespace Translations
variable (T : Translations A H)

private theorem adjusted (p : Upper) : coordinates (T.move.trans halve) (doublePlane.trans T.basis) p =
    ((T.coord p).1,(T.coord p).2 - Real.log 2) := by
  apply Prod.ext
  · change T.basis (doublePlane ((1/2)*(T.move p).val 0,(1/2)*(T.move p).val 1)) =
      T.basis ((T.move p).val 0,(T.move p).val 1)
    rw [dbl]; apply congrArg
    ext <;> change (2:ℝ)*(1/2*_)=_ <;> ring
  · change Real.log ((1/2)*(T.move p).val 2)=Real.log ((T.move p).val 2)-Real.log 2
    rw [Real.log_mul (by norm_num) (T.move p).property.ne']; simp; ring

/-- The same translation subgroup, with the horosphere moved one log 2 unit inside. -/
def deeper : Translations A H where
  move := T.move.trans halve
  isometry p q := (halve_metric _ _).trans (T.isometry p q)
  basis := doublePlane.trans T.basis
  periods := T.periods
  translate h p := by
    simp only [adjusted]
    have eqn := T.translate h p
    change T.coord (A.rho h.val p)=_ at eqn
    rw [eqn]; rfl

private theorem deep_mem (p : Upper) : p∈T.deeper.region ↔ 2≤(T.move p).val 2 := by
  change 0≤Real.log ((1/2)*(T.move p).val 2) ↔ _
  rw [Real.log_nonneg_iff (mul_pos (by norm_num) (T.move p).property)]
  constructor <;> intro h <;> linarith

/-- The open horoball of height greater than one. -/
def openRegion : Set Upper := {p | 1 < (T.move p).val 2}
def OpenPrecise : Prop := ∀ g:G,∀ p∈T.openRegion,A.rho g p∈T.openRegion → g∈H

private theorem near_deep (p q : Upper) (hp : 2≤p.val 2) (h : coshDistance q p<5/4) : 1<q.val 2 := by
  by_contra! low
  have y : 0≤(p.val 2-2*q.val 2)*(2*p.val 2-q.val 2) :=
    mul_nonneg (by linarith) (by linarith)
  simp only [coshDistance,Fin.sum_univ_three] at h
  have den : 0<2*q.val 2*p.val 2 := mul_pos (mul_pos (by norm_num) q.property) p.property
  have t:= (div_lt_iff₀ den).mp (lt_sub_iff_add_lt'.mpr h)
  nlinarith [sq_nonneg (q.val 0-p.val 0),sq_nonneg (q.val 1-p.val 1)]

private theorem near_cont (q : Upper) : Continuous fun p => coshDistance q p := by
  have coord (i : Fin 3) : Continuous fun p : Upper=>p.val i := (continuous_apply i).comp continuous_subtype_val
  simp only [coshDistance, Fin.sum_univ_three]
  apply continuous_const.add
  apply Continuous.div
  · exact (((continuous_const (y:=q.val 0)).sub (coord 0)).pow 2).add (((continuous_const (y:=q.val 1)).sub (coord 1)).pow 2) |>.add (((continuous_const (y:=q.val 2)).sub (coord 2)).pow 2)
  · exact continuous_const.mul (coord 2)
  · intro x; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) q.property) x.property).ne'

private theorem coset_eq (precise : T.OpenPrecise) (x : Upper) {k l : G ⧸ H}
    (hk : (A.rho k.out).symm x∈T.openRegion) (hl : (A.rho l.out).symm x∈T.openRegion) : k=l := by
  let g:=k.out⁻¹*l.out
  have e : A.rho g ((A.rho l.out).symm x)=(A.rho k.out).symm x := by
    simp [g,Homeomorph.mul_apply]
  have mem:=precise g _ hl (e ▸ hk)
  exact (Quotient.out_eq' k).symm.trans ((Quotient.sound (QuotientGroup.leftRel_apply.mpr mem)).trans (Quotient.out_eq' l))

theorem deep_locallyFinite (precise : T.OpenPrecise) : T.deeper.LocallyFiniteTranslates := by
  intro x
  let n : Set Upper := {p | coshDistance x p<5/4}
  have hN : n∈𝓝 x := (isOpen_lt (near_cont x) continuous_const).mem_nhds
    (by simp [n,coshDistance]; norm_num : x∈n)
  refine ⟨n,hN,Set.Subsingleton.finite ?_⟩
  have nearby (k : G ⧸ H) (h : (A.rho k.out '' T.deeper.region ∩ n).Nonempty) :
      (A.rho k.out).symm x∈T.openRegion := by
    obtain ⟨_,⟨p,hp,rfl⟩,h⟩:=h
    apply near_deep (T.move p) _ ((T.deep_mem p).1 hp)
    rw [T.isometry,←A.isometry k.out,Homeomorph.apply_symm_apply]
    exact h
  exact fun k hk l hl=>T.coset_eq precise x (nearby k hk) (nearby l hl)

theorem deep_precise (precise : T.OpenPrecise) : T.deeper.Precise := by
  intro g p hp hgp
  have inc (z : Upper) (h : z∈T.deeper.region) : z∈T.openRegion :=
    lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((T.deep_mem z).mp h)
  exact precise g p (inc _ hp) (inc _ hgp)
end Translations

/-- Finite-volume noncompact hyperbolic three-manifolds have an open rank-two
horoball cusp at one end, with precisely invariant translates. -/
def OpenCuspTheorem : Prop := ∀ (G : Type) [Group G] (A : Lattice G), ¬CompactSpace (Orbit A.rho) →
  ∃ (H : Subgroup G) (T : Translations A H), T.OpenPrecise

theorem OpenCuspTheorem.truncated (h : OpenCuspTheorem) : TruncatedCusp := by
  apply CuspTheorem.truncated
  intro G _ A nc
  obtain ⟨H,T,pr⟩:=h G A nc
  exact ⟨H,T.deeper,T.deep_precise pr,T.deep_locallyFinite pr⟩
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.Translations.deep_locallyFinite
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.OpenCuspTheorem.truncated
