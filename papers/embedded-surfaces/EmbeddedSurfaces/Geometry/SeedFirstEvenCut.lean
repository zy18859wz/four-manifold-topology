import EmbeddedSurfaces.Geometry.SeedFirstEvenLines

/-! Cutting a page along a through-port chord leaves a connected page.
The two exterior regions in its square lift join through the split port,
and the middle region joins them through the interleaved partner port. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.Seed.FirstEvenLines
open ProductMarking HeightBall FirstChords PageGaps PolygonTransport
variable {g : ℕ}

private def Same (x y : ℝ) := (x<0 ∧ y<0) ∨ (0<x ∧ 0<y)
private theorem combine {x y : ℝ} (same : Same x y) (t : unitInterval) :
    (1-t.val)*x+t.val*y≠0 := by
  by_cases h : t=1
  · subst t; simpa using (show y≠0 from same.elim (fun k => k.2.ne) (fun k => k.2.ne'))
  have pos := sub_pos.mpr (lt_of_le_of_ne t.property.2 (fun k => h (Subtype.ext k)))
  rcases same with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg pos hx) (mul_nonpos_of_nonneg_of_nonpos t.2.1 hy.le)).ne
  · exact (add_pos_of_pos_of_nonneg (mul_pos pos hx) (mul_nonneg t.2.1 hy.le)).ne'

private theorem join (a b : unitInterval) (i : Fin g) (u v : Square)
    (h₁ : Same (diff a i false u.val) (diff a i false v.val))
    (h₂ : Same (diff b i true u.val) (diff b i true v.val)) :
    JoinedIn (range (arc a b i false))ᶜ (quotient g u) (quotient g v) := by
  refine ⟨(segment u v).map (quotient g).continuous,?_⟩
  intro t h
  rcases (arc_lifts a b i false _).mp h with e|e
  · rw [affine] at e; exact combine h₁ t e
  · rw [affine] at e; exact combine h₂ t e

private theorem at_port (a : unitInterval) (i j : Fin g) (b c : Bool) (t : unitInterval) :
    diff a i b (port j c t).val=(port j c t).val.1-(port i b half).val.1 := by
  change _-((1-((1:ℝ)+1)/2)*_+((1+1)/2)*_)=_; ring

private theorem in_order (i j : Fin g) (b c : Bool) (t v : unitInterval) (h : slot i b < slot j c) :
    (port i b t).val.1<(port j c v).val.1 := by
  have a:=(port_bounds i b t).2; have k:=(port_bounds j c v).1
  have far : (position (slot i b):ℝ)+10 ≤ position (slot j c) := by exact_mod_cast position_gap h
  apply (mul_lt_mul_iff_left₀ (show 0<16*radius g from mul_pos (by norm_num) (radius_pos g))).mp
  linarith

/-- The complementary path construction needs one interleaved pair. -/
theorem page_cut {a b : unitInterval} (hab : a<b) (i j : Fin g) (c : Bool)
    (left : slot i false < slot j c) (right : slot j c < slot i true)
    (other : slot j (!c) < slot i false ∨ slot i true < slot j (!c)) :
    IsPathConnected (range (arc a b i false))ᶜ := by
  let l:=port i false 0
  let k:=port i true 0
  let m:=port j c half
  let n:=port j (!c) half
  let A:=fun z : Square => diff a i false z.val
  let B:=fun z : Square => diff b i true z.val
  have ord (z) : B z < A z := sub_lt_sub_left (ordered hab i z) _
  have ll : A l<0 := by
    rw [show A l=(port i false 0).val.1-(port i false half).val.1 from at_port ..,sub_neg]
    change ((position (slot i false):ℝ)-1+2*0)/(16*radius g)<((position (slot i false):ℝ)-1+2*(1/2))/(16*radius g)
    apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) (radius_pos g)); linarith
  have kk : 0<B k := by
    rw [show B k=(port i true 0).val.1-(port i true half).val.1 from at_port ..,sub_pos]
    change ((position (slot i true):ℝ)-1+2*(1-1/2))/(16*radius g)<((position (slot i true):ℝ)-1+2*(1-0))/(16*radius g)
    apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) (radius_pos g)); linarith
  have ma : 0<A m := by
    rw [show A m=(port j c half).val.1-(port i false half).val.1 from at_port ..,sub_pos]
    exact in_order _ _ _ _ _ _ left
  have mb : B m<0 := by
    rw [show B m=(port j c half).val.1-(port i true half).val.1 from at_port ..,sub_neg]
    exact in_order _ _ _ _ _ _ right
  have same : quotient g l=quotient g k := identified i false 0
  have same' : quotient g m=quotient g n := identified j c half
  let Z:=(range (arc a b i false))ᶜ
  have leftside (z) (hz : A z<0) : JoinedIn Z (quotient g l) (quotient g z) :=
    join a b i l z (Or.inl ⟨ll,hz⟩) (Or.inl ⟨(ord l).trans ll,(ord z).trans hz⟩)
  have rightside (z) (hz : 0<B z) : JoinedIn Z (quotient g l) (quotient g z) := same ▸
    join a b i k z (Or.inr ⟨kk.trans (ord k),hz.trans (ord z)⟩) (Or.inr ⟨kk,hz⟩)
  have middle : JoinedIn Z (quotient g l) (quotient g m) := by
    rw [same']
    rcases other with h|h
    · apply leftside
      rw [show A n=(port j (!c) half).val.1-(port i false half).val.1 from at_port ..,sub_neg]
      exact in_order _ _ _ _ _ _ h
    · apply rightside
      rw [show B n=(port j (!c) half).val.1-(port i true half).val.1 from at_port ..,sub_pos]
      exact in_order _ _ _ _ _ _ h
  refine ⟨quotient g l,(leftside l ll).mem.1,?_⟩
  intro y hy; obtain ⟨z,rfl⟩:=Quotient.mk_surjective y
  have nz := not_or.mp (fun h => hy ((arc_lifts a b i false z).mpr h))
  by_cases h : A z<0
  · exact leftside z h
  by_cases k : 0<B z
  · exact rightside z k
  exact middle.trans (join a b i m z (Or.inr ⟨ma,lt_of_le_of_ne (le_of_not_gt h) (fun e => nz.1 e.symm)⟩)
    (Or.inl ⟨mb,lt_of_le_of_ne (le_of_not_gt k) nz.2⟩))

def i₀ (r : ℕ) (hr : 0<r) : Fin (2*r) := ⟨0,by omega⟩
def i₁ (r : ℕ) (hr : 0<r) : Fin (2*r) := ⟨1,by omega⟩
theorem cuts (r : ℕ) (hr : 0<r) {a b : unitInterval} (hab : a<b) :
    IsPathConnected (range (arc a b (i₀ r hr) false))ᶜ ∧ IsPathConnected (range (arc b a (i₁ r hr) true))ᶜ := by
  have slot' (v : Bool) : slot (i₀ r hr) v=(if v then 2 else 0) ∧ slot (i₁ r hr) v=(if v then 3 else 1) := by
    have h : 1<2*r := by omega
    cases v <;> simp [slot,i₀,i₁,h]
  have hrange : range (arc b a (i₁ r hr) true)=range (arc a b (i₁ r hr) false) := by
    rw [arc_images,arc_images]; exact union_comm ..
  rw [hrange]
  constructor
  · apply page_cut hab (i₀ r hr) (i₁ r hr) false <;> simp [slot']
  · apply page_cut hab (i₁ r hr) (i₀ r hr) true <;> simp [slot']
end EmbeddedSurfaces.Geometry.Seed.FirstEvenLines
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenLines.page_cut
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenLines.cuts
