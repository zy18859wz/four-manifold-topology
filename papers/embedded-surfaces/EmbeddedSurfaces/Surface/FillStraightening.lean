import EmbeddedSurfaces.Surface.FillColumn

/-! The complement is a round sphere cut along a single closed circular arc. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped BigOperators
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Column

def roundSlit (g : ℕ) : Set Space := {p |
  p.1^2+p.2.1^2+p.2.2^2=(radius g)^2 ∧ (p.1<2 ∨ p.2.1≠0)}

namespace Straighten
variable {g : ℕ}
def thick (g : ℕ) (x y : ℝ) := Real.sqrt (∏ i : Fin g, hole i (x,y))
private theorem thick_cont (g : ℕ) : Continuous (fun q : Plane => thick g q.1 q.2) := by unfold thick hole; fun_prop
private theorem thick_pos {x y : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) : 0<thick g x y :=
  Real.sqrt_pos.mpr (Finset.prod_pos (fun i _ => h i))
private theorem level_iff {x y z : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) :
    (x,y,z)∈surface g ↔ z^2=(ceiling g x-y^2)*(thick g x y)^2 := by
  change z^2-profile g (x,y)=0 ↔ _
  unfold profile outer ceiling thick; dsimp
  rw [Real.sq_sqrt (Finset.prod_pos (fun i _ => h i)).le,sub_eq_zero]

def Y (g : ℕ) (x y : ℝ) := signed y (y^2-floor g x)/scale g x
def Yinv (g : ℕ) (x y : ℝ) := signed y ((y*scale g x)^2+floor g x)

private theorem yclean {x y : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) (ne : y≠0) : floor g x<y^2 := by
  apply floor_lt.mpr
  refine ⟨sq_pos_of_ne_zero ne,fun i => ?_⟩
  have a:=h i; change 0<(x-center i)^2+y^2-1 at a; linarith

private theorem allowed {x y : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) : floor g x≤y^2 := by
  refine floor_le.mpr ⟨sq_nonneg _,fun i => ?_⟩
  have a:=h i; change 0<(x-center i)^2+y^2-1 at a; linarith

private theorem unsign {x y : ℝ} (side : x<2 ∨ y≠0) : ∀ i : Fin g, 0<hole i (x,Yinv g x y) := by
  intro i
  change 0<(x-center i)^2+(signed y ((y*scale g x)^2+floor g x))^2-1
  rw [signed_sq (add_nonneg (sq_nonneg _) (floor_nonneg ..))]
  rcases side with l|r
  · linarith [left l i,sq_nonneg (y*scale g x),floor_nonneg g x]
  · linarith [(floor_le.mp (le_refl (floor g x))).2 i,sq_pos_of_ne_zero (mul_ne_zero r (scale_pos g x).ne')]

private theorem side_fwd {x y : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) (side : x<2 ∨ y≠0) :
    x<2 ∨ Y g x y≠0 := by
  rcases side with l|ne; exact Or.inl l
  apply Or.inr; unfold Y; apply div_ne_zero _ (scale_pos ..).ne'
  have a:=(Real.sqrt_pos.mpr (sub_pos.mpr (yclean h ne))).ne'
  unfold signed; split <;> simpa using a

private theorem side_inv {x y : ℝ} (side : x<2 ∨ y≠0) : x<2 ∨ Yinv g x y≠0 := by
  rcases side with l|ne; exact Or.inl l
  refine Or.inr ?_
  have a := (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ne (scale_pos g x).ne')) (floor_nonneg g x))).ne'
  unfold Yinv signed; split <;> simpa using a

private theorem sphere_fwd {x y z : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) (surf : (x,y,z)∈surface g) :
    x^2+(Y g x y)^2+(z/thick g x y/scale g x)^2=(radius g)^2 := by
  have hs:=(level_iff h).mp surf
  have a := area g x
  unfold Y
  rw [div_pow,signed_sq (sub_nonneg.mpr (allowed h)),div_pow,div_pow,hs,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (thick_pos h).ne')]
  field_simp [(scale_pos g x).ne']
  unfold ceiling at a ⊢
  linear_combination -a

private theorem sphere_inv {x y z : ℝ} (side : x<2 ∨ y≠0) (sphere : x^2+y^2+z^2=(radius g)^2) :
    (x,Yinv g x y,z*scale g x*thick g x (Yinv g x y))∈surface g := by
  rw [level_iff (unsign side),mul_pow]; congr 1
  unfold Yinv; rw [signed_sq (add_nonneg (sq_nonneg _) (floor_nonneg ..)),mul_pow,mul_pow]
  have a:=area g x
  unfold ceiling at a ⊢
  linear_combination (scale g x)^2*sphere+a

def forward (hg : 0<g) (p : complement g) : roundSlit g :=
  let x:=p.val.val.1
  let y:=p.val.val.2.1
  let h:=(coordinates hg p.val).mp p.property
  ⟨(x,Y g x y,p.val.val.2.2/thick g x y/scale g x),
    sphere_fwd h.1 p.val.property,side_fwd h.1 h.2⟩

def backward (hg : 0<g) (p : roundSlit g) : complement g :=
  let x:=p.val.1
  let y:=p.val.2.1
  let v:=Yinv g x y
  let q : surface g := ⟨(x,v,p.val.2.2*scale g x*thick g x v),sphere_inv p.property.2 p.property.1⟩
  ⟨q,(coordinates hg q).mpr ⟨unsign p.property.2,side_inv p.property.2⟩⟩

private theorem yleft {x y : ℝ} (h : ∀ i : Fin g, 0<hole i (x,y)) : Yinv g x (Y g x y)=y :=
  signed_inverse (allowed h) (scale_pos ..) (yclean h)
private theorem yright (x y : ℝ) : Y g x (Yinv g x y)=y := signed_forward (floor_nonneg ..) (scale_pos ..)

private theorem f_cont (hg : 0<g) : Continuous (forward (g:=g) hg) := by
  let x (p : complement g) := p.val.val.1
  let y (p : complement g) := p.val.val.2.1
  let z (p : complement g) := p.val.val.2.2
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cz : Continuous z := by unfold z; fun_prop
  have cs := (scale_cont g).comp cx
  have fm := (floor_cont g).comp cx
  have ct := (thick_cont g).comp (cx.prodMk cy)
  have lab (p : complement g) := (coordinates hg p.val).mp p.property
  have d : Continuous (fun p => signed (y p) (y p^2-floor g (x p))) :=
    signed_cont cy ((cy.pow 2).sub fm) (fun p h => by
      have b:=allowed (lab p).1
      change floor g (x p)≤y p^2 at b
      rw [h] at b ⊢; linarith [floor_nonneg g (x p)])
  apply Continuous.subtype_mk
  exact cx.prodMk ((d.div cs (fun p => (scale_pos ..).ne')).prodMk ((cz.div ct
    (fun p => (thick_pos (lab p).1).ne')).div cs (fun p => (scale_pos ..).ne')))

private theorem b_cont (hg : 0<g) : Continuous (backward (g:=g) hg) := by
  let x (p : roundSlit g) := p.val.1
  let y (p : roundSlit g) := p.val.2.1
  let z (p : roundSlit g) := p.val.2.2
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cz : Continuous z := by unfold z; fun_prop
  have cs := (scale_cont g).comp cx
  have d : Continuous (fun p => Yinv g (x p) (y p)) := by
    apply signed_cont cy (((cy.mul cs).pow 2).add ((floor_cont g).comp cx))
    intro p hy
    have left : x p<2 := p.property.2.resolve_right (by simpa only [not_not] using hy)
    simp [hy,floor_left left]
  exact (cx.prodMk (d.prodMk ((cz.mul cs).mul ((thick_cont g).comp (cx.prodMk d))))).subtype_mk _ |>.subtype_mk _

def equivalence (hg : 0<g) : complement g ≃ₜ roundSlit g where
  toFun := forward hg
  invFun := backward hg
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    let x:=p.val.val.1
    let y:=p.val.val.2.1
    have h:=(coordinates hg p.val).mp p.property
    change (x,Yinv g x (Y g x y),p.val.val.2.2/thick g x y/scale g x*scale g x*thick g x (Yinv g x (Y g x y)))=_
    rw [yleft h.1,div_mul_cancel₀ _ (scale_pos ..).ne',div_mul_cancel₀ _ (thick_pos h.1).ne']
  right_inv p := by
    apply Subtype.ext
    let x:=p.val.1
    let y:=p.val.2.1
    change (x,Y g x (Yinv g x y),p.val.2.2*scale g x*thick g x (Yinv g x y)/thick g x (Yinv g x y)/scale g x)=_
    rw [yright,mul_div_cancel_right₀ _ (thick_pos (g:=g) (unsign p.property.2)).ne',
      mul_div_cancel_right₀ _ (scale_pos ..).ne']
  continuous_toFun := f_cont hg
  continuous_invFun := b_cont hg

end Straighten
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Straighten.equivalence
