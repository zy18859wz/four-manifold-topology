import ChainVIIPolygonLift
import EmbeddedSurfaces.Surface.FillNonseparating
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Compactify a round sphere slit along the closed arc x≥2, y=0 by an
actual closed disk. Doubling the angle on an upper hemisphere supplies the two
banks. Radial projection from the interior point (2,0,0) moves the half great
circle to the prescribed arc. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedSlit
open Labels.PolygonLift LabelDisk
abbrev Disk := Ball ℂ
def sphere (R : ℝ) : Set Space := {q | q.1^2+q.2.1^2+q.2.2^2=R^2}

private theorem sq_norm (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

def height (p : Disk) : ℝ := Real.sqrt (1-‖p.val‖^2)
def root (p : Disk) : ℂ := ⟨p.val.re,height p⟩
private theorem height_sq (p : Disk) : height p ^ 2 = 1-‖p.val‖^2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr p.property) (show 0 ≤ 1+‖p.val‖ by positivity)]
private theorem hr (p : Disk) : ‖root p‖^2=1-p.val.im^2 := by
  rw [sq_norm]; change p.val.re^2+height p^2=_
  rw [height_sq,sq_norm]; ring

private theorem height_pos (p : Disk) : 0<height p ↔ ‖p.val‖<1 := by
  rw [height,Real.sqrt_pos]
  constructor
  · intro h; nlinarith [sq_nonneg (‖p.val‖-1)]
  · intro h; nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+‖p.val‖ by positivity)]

def unit (p : Disk) : sphere 1 :=
  ⟨((root p ^ 2).re,(root p ^ 2).im,p.val.im * Real.sqrt (1+‖root p‖^2)),by
    change _^2+_^2+(_*_)^2=(1:ℝ)^2
    rw [← sq_norm,norm_pow,mul_pow,Real.sq_sqrt (by positivity),hr]
    ring⟩

theorem unit_cont : Continuous unit := by
  apply Continuous.subtype_mk
  have hc : Continuous root := by
    have he : root = fun p : Disk => (p.val.re : ℂ)+(height p : ℂ)*Complex.I := by
      funext p; apply Complex.ext <;> simp [root]
    rw [he]; unfold height; fun_prop
  fun_prop

theorem unit_face (p : Disk) :
    ‖p.val‖<1 ↔ (unit p).val.1<0 ∨ (unit p).val.2.1≠0 := by
  rw [← height_pos]
  change 0<height p ↔ (root p^2).re<0 ∨ (root p^2).im≠0
  simp only [sq,Complex.mul_re,Complex.mul_im,root]
  have hh := Real.sqrt_nonneg (1-‖p.val‖^2)
  change 0 ≤ height p at hh
  constructor
  · intro h
    by_cases z : p.val.re=0
    · left; rw [z]; nlinarith
    · right; intro e; apply mul_ne_zero z h.ne'; linarith
  · intro h
    by_contra! hn
    have e := le_antisymm hn hh
    rw [e] at h; rcases h with h|h
    · simp at h; nlinarith [sq_nonneg p.val.re]
    · simp at h

private theorem unit_eq {p q : Disk} (h : unit p=unit q) :
    (root p = root q ∨ root p = -root q) ∧ p.val.im = q.val.im := by
  have e : root p^2 = root q^2 := Complex.ext
    (congrArg (fun v : sphere 1 => v.val.1) h) (congrArg (fun v : sphere 1 => v.val.2.1) h)
  have hm : ‖root p‖=‖root q‖ := by
    have n := congrArg norm e; simp only [norm_pow] at n
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp n
  refine ⟨sq_eq_sq_iff_eq_or_eq_neg.mp e,?_⟩
  have ze := congrArg (fun v : sphere 1 => v.val.2.2) h
  change _*Real.sqrt (1+‖root p‖^2)=_*Real.sqrt (1+‖root q‖^2) at ze
  rw [hm] at ze
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne' ze

theorem unit_interior_unique {p q : Disk} (hp : ‖p.val‖<1) (h : unit p=unit q) : p=q := by
  obtain ⟨a,hz⟩:=unit_eq h
  apply Subtype.ext; apply Complex.ext _ hz
  rcases a with a|a
  · exact (show (root p).re = (root q).re from congrArg Complex.re a)
  · have hh := congrArg Complex.im a
    change height p = -height q at hh
    exact False.elim ((not_le_of_gt ((height_pos p).mpr hp)) (hh ▸ neg_nonpos.mpr (Real.sqrt_nonneg _)))

theorem unit_finite (s : sphere 1) : (unit ⁻¹' {s}).Finite := by
  classical
  let test (p : ↥(unit ⁻¹' {s})) := decide (0 ≤ p.val.val.re)
  apply Finite.of_injective test
  rintro ⟨p,hp⟩ ⟨q,hq⟩ e
  have eqn : unit p = unit q := (show unit p=s from hp).trans (show unit q=s from hq).symm
  obtain ⟨a,hz⟩ := unit_eq eqn
  apply Subtype.ext; apply Subtype.ext; apply Complex.ext _ hz
  rcases a with a|a
  · exact (show (root p).re = (root q).re from congrArg Complex.re a)
  · have sign : 0≤p.val.re ↔ 0≤q.val.re := by simpa [test] using e
    have eqn : p.val.re= -q.val.re := congrArg Complex.re a
    by_cases hp : 0≤p.val.re <;> first | linarith [sign.mp hp] | linarith [mt sign.mpr hp]

private theorem upper_root (z : ℂ) : ∃ a : ℂ, a^2=z ∧ 0 ≤ a.im := by
  let w := z ^ (1/2:ℂ)
  have e : w^2=z := by
    rw [show w^2 = z^((1/2:ℂ)*(2:ℕ)) from (Complex.cpow_mul_nat ..).symm]
    norm_num
  by_cases pos : 0 ≤ w.im
  · exact ⟨w,e,pos⟩
  · exact ⟨-w,by simpa using e, by simpa using (le_of_not_ge pos)⟩

theorem unit_surjective : Surjective unit := by
  rintro ⟨⟨x,y,z⟩,eqn⟩
  change x^2+y^2+z^2=(1:ℝ)^2 at eqn
  obtain ⟨a,ha,nonneg⟩:=upper_root (Complex.mk x y)
  have esq : (‖a‖^2)^2=x^2+y^2 := by rw [← norm_pow,ha,sq_norm]
  let k := Real.sqrt (1+‖a‖^2)
  have kpos : 0<k := Real.sqrt_pos.mpr (by positivity)
  have ksq : k^2=1+‖a‖^2 := Real.sq_sqrt (by positivity)
  have ez : (z/k)^2=1-‖a‖^2 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ kpos.ne'),ksq]; nlinarith
  let v := Complex.mk a.re (z/k)
  have nv : ‖v‖^2=1-a.im^2 := by
    rw [sq_norm]; change a.re^2+(z/k)^2=_
    rw [ez,sq_norm]; ring
  have le : ‖v‖≤1 := by nlinarith [sq_nonneg (‖v‖-1),sq_nonneg a.im]
  let p : Disk := ⟨v,le⟩
  have eh : height p=a.im := by
    change Real.sqrt (1-‖v‖^2)=_
    rw [nv,sub_sub_cancel,Real.sqrt_sq nonneg]
  have er : root p=a := Complex.ext rfl eh
  refine ⟨p,Subtype.ext ?_⟩
  change ((root p^2).re,(root p^2).im,(z/k)*Real.sqrt (1+‖root p‖^2))=_
  rw [er,ha,show Real.sqrt (1+‖a‖^2)=k from rfl,div_mul_cancel₀ _ kpos.ne']


private theorem Rgt (g : ℕ) : 2<radius g := by unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) g]

def rayLength (g : ℕ) (x : ℝ) := Real.sqrt (4*x^2 + (radius g)^2-4) - 2*x

private theorem ray_pos (g : ℕ) (x : ℝ) : 0<rayLength g x := by
  have r := Rgt g
  have pos : 0 < 4*x^2+(radius g)^2-4 := by nlinarith [sq_nonneg x,sq_nonneg (radius g-2)]
  have hs := Real.sq_sqrt pos.le
  have nonneg := Real.sqrt_nonneg (4*x^2+(radius g)^2-4)
  unfold rayLength
  by_contra! hn
  have h := mul_nonneg (show 0 ≤ 2*x-Real.sqrt (4*x^2+(radius g)^2-4) by linarith)
    (show 0 ≤ 2*x+Real.sqrt (4*x^2+(radius g)^2-4) by linarith)
  nlinarith [sq_nonneg (radius g-2)]

private theorem ray_eq (g : ℕ) (x : ℝ) :
    (rayLength g x)^2+4*x*rayLength g x+4=(radius g)^2 := by
  have r:=Rgt g
  unfold rayLength
  nlinarith [Real.sq_sqrt (show 0 ≤ 4*x^2+(radius g)^2-4 by nlinarith [sq_nonneg x,sq_nonneg (radius g-2)])]

def ray (g : ℕ) (q : sphere 1) : sphere (radius g) :=
  let t:=rayLength g q.val.1
  ⟨(2+t*q.val.1,t*q.val.2.1,t*q.val.2.2),by
    have h := q.property
    change q.val.1^2+q.val.2.1^2+q.val.2.2^2=1^2 at h
    change (2+t*q.val.1)^2+(t*q.val.2.1)^2+(t*q.val.2.2)^2=_
    linear_combination t^2*h + ray_eq g q.val.1⟩

theorem ray_cont (g : ℕ) : Continuous (ray g) := by
  apply Continuous.subtype_mk
  unfold rayLength
  fun_prop

private def len (p : Space) := Real.sqrt ((p.1-2)^2+p.2.1^2+p.2.2^2)

private theorem len_sq (p : Space) : len p ^ 2 = (p.1-2)^2+p.2.1^2+p.2.2^2 :=
  Real.sq_sqrt (by positivity)

private theorem len_pos {g : ℕ} (p : sphere (radius g)) : 0 < len p.val := by
  unfold len
  apply Real.sqrt_pos.mpr
  by_contra! h
  have eqn := p.property
  change p.val.1^2+p.val.2.1^2+p.val.2.2^2=(radius g)^2 at eqn
  have x : p.val.1=2 := by nlinarith [sq_nonneg p.val.2.1,sq_nonneg p.val.2.2]
  have y : p.val.2.1=0 := by nlinarith [sq_nonneg p.val.2.2,sq_nonneg (p.val.1-2)]
  have z : p.val.2.2=0 := by nlinarith [sq_nonneg p.val.2.1,sq_nonneg (p.val.1-2)]
  rw [x,y,z] at eqn
  nlinarith [Rgt g,sq_nonneg (radius g-2)]

private def invRay (g : ℕ) (p : sphere (radius g)) : sphere 1 :=
  let t := len p.val
  ⟨((p.val.1-2)/t,p.val.2.1/t,p.val.2.2/t),by
    change (_/t)^2+(_/t)^2+(_/t)^2=1^2
    rw [div_pow,div_pow,div_pow,←add_div,←add_div,← len_sq,div_self (pow_ne_zero _ (len_pos p).ne'),one_pow]⟩

private theorem inv_left (g : ℕ) (p : sphere 1) : invRay g (ray g p)=p := by
  let t:=rayLength g p.val.1
  have tpos : 0<t := ray_pos _ _
  have eqn := p.property
  change p.val.1^2+p.val.2.1^2+p.val.2.2^2=1^2 at eqn
  have h : len (ray g p).val=t := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) tpos.le).mp
    change len (ray g p).val ^2 = t^2
    rw [len_sq]
    change (2+t*p.val.1-2)^2+(t*p.val.2.1)^2+(t*p.val.2.2)^2=t^2
    linear_combination t^2*eqn
  apply Subtype.ext
  change ((2+t*p.val.1-2)/_,(t*p.val.2.1)/_,(t*p.val.2.2)/_)=_
  rw [h]
  simp [tpos.ne']

theorem ray_bijective (g : ℕ) : Bijective (ray g) := by
  refine ⟨(show LeftInverse (invRay g) (ray g) from inv_left g).injective,fun p => ⟨invRay g p,?_⟩⟩
  let t:=len p.val
  have ppos : 0<t := len_pos p
  let x := (p.val.1-2)/t
  have tx : x*t=p.val.1-2 := div_mul_cancel₀ _ ppos.ne'
  have hh := p.property
  change p.val.1^2+p.val.2.1^2+p.val.2.2^2=(radius g)^2 at hh
  have eqn : t^2+4*x*t+4=(radius g)^2 := by
    rw [mul_assoc,tx]; change len p.val ^2+4*(p.val.1-2)+4=_
    rw [len_sq]; nlinarith only [hh]
  have mu := ray_eq g x
  have rpos := ray_pos g x
  have uniq : rayLength g x=t := by
    by_contra ne
    have q : (rayLength g x-t)*(rayLength g x+t+4*x)=0 := by linear_combination mu-eqn
    have sum := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr ne)
    have : rayLength g x*t=4-(radius g)^2 := by linear_combination t*sum-eqn
    nlinarith [mul_pos rpos ppos,Rgt g,sq_nonneg (radius g-2)]
  apply Subtype.ext
  change (2+rayLength g x*x,rayLength g x*(p.val.2.1/t),rayLength g x*(p.val.2.2/t))=_
  rw [uniq,mul_comm t x,tx]
  simp [mul_div_cancel₀ _ ppos.ne']

def folded (g : ℕ) : Disk → sphere (radius g) := ray g ∘ unit

theorem folded_cont (g : ℕ) : Continuous (folded g) := (ray_cont g).comp unit_cont
theorem folded_surj (g : ℕ) : Surjective (folded g) := (ray_bijective g).surjective.comp unit_surjective
theorem folded_finite (g : ℕ) (y) : ((folded g) ⁻¹' {y}).Finite := by
  obtain ⟨z,rfl⟩:=(ray_bijective g).surjective y
  exact (unit_finite z).subset (fun _ h => (ray_bijective g).injective h)

theorem folded_face (g : ℕ) (p : Disk) : ‖p.val‖<1 ↔
    (folded g p).val.1<2 ∨ (folded g p).val.2.1 ≠ 0 := by
  rw [unit_face]
  let x := (unit p).val.1
  let y := (unit p).val.2.1
  let t := rayLength g x
  have pos : 0<t := ray_pos _ _
  change x<0 ∨ y≠0 ↔ 2+t*x<2 ∨ t*y≠0
  have eh : t*x<0 ↔ x<0 := by
    constructor
    · intro h; by_contra! hn; exact (not_lt.mpr (mul_nonneg pos.le hn)) h
    · exact mul_neg_of_pos_of_neg pos
  simp [eh,pos.ne']

theorem folded_interior_unique (g : ℕ) {p q : Disk} (hp : ‖p.val‖<1)
    (e : folded g p=folded g q) : p=q := unit_interior_unique hp ((ray_bijective g).injective e)

#print axioms folded_surj
#print axioms folded_finite
#print axioms folded_interior_unique

end EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedSlit
