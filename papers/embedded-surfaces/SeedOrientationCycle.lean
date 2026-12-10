import SingularSquare
import EmbeddedSurfaces.Geometry.SeedFaceStrips

/-! An integral singular 2-cycle on the actual polynomial surface. It is
assembled from the four face charts by cutting their parameter rectangles
at every hole endpoint and triangulating each resulting rectangle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory Set Topology Function TauCeti TauCeti.TopCat
namespace EmbeddedSurfaces.Geometry.Seed.Faces
open SingularSquare
variable {g : ℕ}
private abbrev X (g : ℕ) := TopCat.of (surface g)
private abbrev Cₙ (g n : ℕ) := (chains (X g)).X n

private def alt {A : Type*} [AddCommGroup A] (h : Bool → Bool → A) : A :=
  (h false false-h false true)-(h true false-h true true)

private theorem alt_y {A : Type*} [AddCommGroup A] (h : Bool → Bool → A)
    (e : ∀ b, h false b=h true b) : alt h = 0 := by simp only [alt,e,sub_self]
private theorem alt_z {A : Type*} [AddCommGroup A] (h : Bool → Bool → A)
    (e : ∀ a, h a false=h a true) : alt h = 0 := by simp only [alt,e,sub_self]

private def chartSquare (a b : Bool) (x y : Axis g) : C(unitInterval × unitInterval,X g) :=
  (face a b).comp ((along x y).prodMap (.id _))

private def columnPath (a b : Bool) (x : Axis g) : C(unitInterval,X g) :=
  (face a b).comp ((ContinuousMap.const _ x).prodMk (.id _))

private def column (x : Axis g) : Cₙ g 1 := alt fun a b => pathChain ℤ (columnPath a b x)
private def stripChain (x y : Axis g) : Cₙ g 2 := alt fun a b => fill (chartSquare a b x y)
private def row (x y : Axis g) (t : unitInterval) : Cₙ g 1 :=
  alt fun a b => pathChain ℤ (horizontal (chartSquare a b x y) t)

private theorem left_column (x y : Axis g) (a b : Bool) :
    vertical (chartSquare a b x y) 0 = columnPath a b x := by
  apply ContinuousMap.ext; intro u; change face a b (along x y 0,u) = face a b (x,u)
  rw [along_zero]
private theorem right_column (x y : Axis g) (a b : Bool) :
    vertical (chartSquare a b x y) 1 = columnPath a b y := by
  apply ContinuousMap.ext; intro u; change face a b (along x y 1,u) = face a b (y,u)
  rw [along_one]

private theorem bound_strip (x y : Axis g) :
    (chains (X g)).d 2 1 (stripChain x y) = column y-column x+row x y 0-row x y 1 := by
  simp only [stripChain,column,alt,row,map_sub,SingularSquare.boundary,right_column,left_column]
  abel

private theorem top_row (x y : Axis g) : row x y 1=0 := by
  apply alt_z
  intro a
  apply congrArg (pathChain ℤ)
  apply ContinuousMap.ext; intro u
  change realization g ((a,false),along x y u,1) = realization g ((a,true),along x y u,1)
  exact (realization_eq _ _).mpr ⟨rfl,Or.inl rfl,Or.inl rfl,Or.inr (Or.inr (Or.inl rfl))⟩

private theorem gap_row (x y : Axis g) (h : ∀ u, ¬openHole (g := g) (along x y u).val) : row x y 0=0 := by
  apply alt_y
  intro b
  apply congrArg (pathChain ℤ)
  apply ContinuousMap.ext; intro u
  change realization g ((false,b),along x y u,0)=realization g ((true,b),along x y u,0)
  exact (realization_eq _ _).mpr ⟨rfl,Or.inl rfl,Or.inr (Or.inr ⟨rfl,h u⟩),Or.inl rfl⟩

private theorem hole_row (x y : Axis g) (h : ∀ u, closedHole (g := g) (along x y u).val) : row x y 0=0 := by
  apply alt_z
  intro a
  apply congrArg (pathChain ℤ)
  apply ContinuousMap.ext; intro u
  change realization g ((a,false),along x y u,0)=realization g ((a,true),along x y u,0)
  exact (realization_eq _ _).mpr ⟨rfl,Or.inl rfl,Or.inl rfl,Or.inr (Or.inr (Or.inr ⟨rfl,h u⟩))⟩

private theorem tip_column (x : Axis g) (h : |x.val|=radius g) : column x=0 := by
  apply alt_y
  intro b
  apply congrArg (pathChain ℤ)
  apply ContinuousMap.ext; intro u
  change realization g ((false,b),x,u)=realization g ((true,b),x,u)
  exact (realization_eq _ _).mpr ⟨rfl,Or.inl rfl,Or.inr (Or.inl h),Or.inl rfl⟩

/-- The sum of the oriented singular triangles along a chosen sweep. -/
private abbrev endpoint {x y : Axis g} (_ : Strips g x y) := y

def sweepChain {x y : Axis g} : Strips g x y → Cₙ g 2
  | .start _ => 0
  | .appendGap p y _ _ => sweepChain p + stripChain (endpoint p) y
  | .appendHole p y _ _ => sweepChain p + stripChain (endpoint p) y

/-- Interior vertical boundaries telescope, while the four face gluings
cancel the roof and floor boundaries as literal singular 1-chains. -/
theorem sweep_boundary {x y : Axis g} (P : Strips g x y) :
    (chains (X g)).d 2 1 (sweepChain P) = column y-column x := by
  induction P with
  | start => simp [sweepChain]
  | appendGap P y h h' ih => simp only [sweepChain,map_add,ih,bound_strip,top_row,gap_row _ _ h']; abel
  | appendHole P y h h' ih => simp only [sweepChain,map_add,ih,bound_strip,top_row,hole_row _ _ h']; abel

/-- An explicit integral singular 2-chain on the polynomial surface. -/
def orientationChain (g : ℕ) := sweepChain (fullSweep g)

theorem orientationChain_cycle (g : ℕ) : (chains (X g)).d 2 1 (orientationChain g) = 0 := by
  rw [orientationChain,sweep_boundary,tip_column (leftTip g) (by simp [leftTip,abs_of_pos (radius_pos g)]),
    tip_column (rightTip g) (by simp [rightTip,abs_of_pos (radius_pos g)]),sub_self]

/-- The homology class of the explicit signed fundamental-cycle candidate.
Generation of integral top homology is a separate statement. -/
def orientationClass (g : ℕ) : Homology 2 (surface g) :=
  (chains (X g)).moduleCatKerHomologyClass (n := 2) (m := 1) ((ComplexShape.down ℕ).next_eq' (show 1+1=2 from rfl)) ⟨orientationChain g,orientationChain_cycle g⟩

private def coefficientRule (σ : C(Convexity.StdSimplex ℝ (Fin 3), X g)) : ℤ := by
  classical
  exact if (σ middleVertex).val.1=radius g ∧ 0 < (σ diagonalMiddle).val.2.1 ∧
      0 < (σ diagonalMiddle).val.2.2 then 1 else 0

/-- Detect the lower triangle of the positive-positive sheet of the last
strip by evaluating two points of the singular simplex. -/
def faceCoefficient (g : ℕ) : Cₙ g 2 →ₗ[ℤ] ℤ := readTriangles coefficientRule

private theorem fraction_interior (x y : Axis g) (h : x<y) :
    ¬tip (along x y middle,middle) := by
  dsimp [tip,along,middle]
  change x.val<y.val at h
  have hx := x.property.1
  have hy := y.property.2
  exact ne_of_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)

private theorem interior_sign (a b : Bool) (x y : Axis g) (h : x<y) :
    (0 < (chartSquare a b x y (middle,middle)).val.2.1 ∧
     0 < (chartSquare a b x y (middle,middle)).val.2.2) ↔ a=true ∧ b=true := by
  let p : Rectangle g := (along x y middle,middle)
  have hp := fraction_interior x y h
  have m₀ : middle ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [middle] at this
  have m₁ : middle ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [middle] at this
  have hy : 0 < ordinate p := lt_of_le_of_ne ((floor_nonneg _ _).trans (ordinate_bounds p).1) (fun z =>
    ((yEdge_iff p).mpr z.symm).elim hp (fun e => m₀ e.1))
  have hz : 0 < magnitude p := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun z =>
    ((zEdge_iff p).mpr z.symm).elim hp (fun e => e.elim m₁ (fun edge => m₀ edge.1)))
  change (0 < signed a (ordinate p) ∧ 0 < signed b (Real.sqrt (profile g (p.1.val,signed a (ordinate p))))) ↔ _
  rw [profile_signed]
  change (0 < signed a (ordinate p) ∧ 0 < signed b (magnitude p)) ↔ _
  cases a <;> cases b <;> simp [signed,hy,hz,not_lt_of_ge hy.le,not_lt_of_ge hz.le]

private theorem strip_coefficient (x y : Axis g) (h : x<y) :
    faceCoefficient g (stripChain x y) = if y=rightTip g then 1 else 0 := by
  classical
  have hx : x.val ≠ radius g := ne_of_lt (lt_of_lt_of_le (show x.val<y.val from h) y.property.2)
  have hy : y.val=radius g ↔ y=rightTip g := by change y.val=(rightTip g).val ↔ _; exact Subtype.ext_iff.symm
  have lower (a b : Bool) :
      coefficientRule ((chartSquare a b x y).comp lowerParameter) =
        if y=rightTip g ∧ a=true ∧ b=true then 1 else 0 := by
    unfold coefficientRule
    simp only [ContinuousMap.comp_apply,lower_vertex,lower_middle]
    change (if (along x y 1).val=radius g ∧ _ then _ else _) = _
    simp only [along_one,hy,interior_sign a b x y h]
  have upper (a b : Bool) : coefficientRule ((chartSquare a b x y).comp upperParameter) = 0 := by
    unfold coefficientRule
    simp only [ContinuousMap.comp_apply,upper_vertex,upper_middle]
    change (if (along x y 0).val=radius g ∧ _ then _ else _) = _
    simp [along_zero,hx]
  simp only [faceCoefficient,stripChain,alt,map_sub,read_fill,lower,upper]
  by_cases e : y=rightTip g <;> simp [e]

private theorem sweep_coefficient {x y : Axis g} (P : Strips g x y) (h : x≠rightTip g) :
    faceCoefficient g (sweepChain P) = if y=rightTip g then 1 else 0 := by
  induction P with
  | start => simp [sweepChain,h]
  | @appendGap z p y lt gap ih =>
    have hne : z≠rightTip g := by
      rintro rfl
      exact (not_lt_of_ge y.property.2) lt
    simp only [sweepChain,map_add,ih,if_neg hne,zero_add,strip_coefficient _ _ lt]
  | @appendHole z p y lt hole ih =>
    have hne : z≠rightTip g := by
      rintro rfl
      exact (not_lt_of_ge y.property.2) lt
    simp only [sweepChain,map_add,ih,if_neg hne,zero_add,strip_coefficient _ _ lt]

/-- The signed cycle is primitive already as an integral singular chain,
with a coefficient homomorphism taking it to +1. -/
theorem orientationChain_primitive (g : ℕ) : faceCoefficient g (orientationChain g) = 1 := by
  have h : leftTip g ≠ rightTip g := by
    intro he; have e := congrArg Subtype.val he
    change -radius g = radius g at e
    linarith [radius_pos g]
  simpa [orientationChain] using sweep_coefficient (fullSweep g) h

private def u₀ : unitInterval := ⟨3/4,by norm_num,by norm_num⟩
private def v₀ : unitInterval := ⟨1/4,by norm_num,by norm_num⟩
private abbrev cutX (g : ℕ) := along (lastCut g) (rightTip g) u₀
/-- A point strictly inside the lower triangle in the last strip of the positive-positive face. -/
def interiorPoint (g : ℕ) : surface g := face true true (cutX g,v₀)

private theorem cutX_bounds (g : ℕ) : (lastCut g).val < (cutX g).val ∧ (cutX g).val < radius g := by
  have h : (lastCut g).val < radius g := lastCut_lt g
  change _ < (1-3/4)*(lastCut g).val + 3/4*radius g ∧ (1-3/4)*(lastCut g).val + 3/4*radius g < _
  constructor <;> linarith

private theorem pointData (g : ℕ) :
    ¬tip (cutX g,v₀) ∧ ¬yEdge (cutX g,v₀) ∧ ¬zEdge (cutX g,v₀) := by
  have H := cutX_bounds g
  have hx := (lastCut g).property.1
  have ht : ¬tip (cutX g,v₀) := ne_of_lt (abs_lt.mpr ⟨lt_of_le_of_lt hx H.1,H.2⟩)
  have v0 : v₀ ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [v₀] at this
  have v1 : v₀ ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [v₀] at this
  exact ⟨ht,fun h => h.elim ht (fun h => v0 h.1),fun h => h.elim ht (fun h => h.elim v1 (fun h => v0 h.1))⟩

private theorem point_face {a b : Bool} {p : Rectangle g}
    (h : face a b p = interiorPoint g) :
    a=true ∧ b=true ∧ p.1=cutX g ∧ p.2=v₀ := by
  have H := (realization_eq ((true,true),cutX g,v₀) ((a,b),p)).mp h.symm
  have N := pointData g
  exact ⟨(H.2.2.1.resolve_right N.2.1).symm,(H.2.2.2.resolve_right N.2.2).symm,
    H.1.symm,(H.2.1.resolve_right N.1).symm⟩

private theorem interval_inj (x y : Axis g) (h : x<y) : Function.Injective (along x y) := by
  intro u v e
  apply Subtype.ext
  have he := congrArg Subtype.val e
  change (1-u.val)*x.val+u.val*y.val = (1-v.val)*x.val+v.val*y.val at he
  have hz : (u.val-v.val)*(y.val-x.val)=0 := by linarith only [he, show (u.val-v.val)*(y.val-x.val) =
      ((1-u.val)*x.val+u.val*y.val)-((1-v.val)*x.val+v.val*y.val) by ring]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (ne_of_gt (show x.val<y.val from h))))

private theorem last_hit {a b : Bool} {u : unitInterval × unitInterval}
    (h : chartSquare a b (lastCut g) (rightTip g) u = interiorPoint g) :
    a=true ∧ b=true ∧ u=(u₀,v₀) := by
  obtain ⟨A,B,x,t⟩ := point_face (a := a) (b := b) (p := (along (lastCut g) (rightTip g) u.1,u.2)) h
  exact ⟨A,B,Prod.ext (interval_inj _ _ (lastCut_lt g) x) t⟩

private theorem previous_strip {x y : Axis g} (lt : x<y) (le : y≤lastCut g) :
    stripChain x y ∈ away (X := X g) (interiorPoint g) 2 := by
  let S := away (X := X g) (interiorPoint g) 2
  have hf (a b : Bool) (k : C(Convexity.StdSimplex ℝ (Fin 3),unitInterval × unitInterval)) :
      triangleChain ((chartSquare a b x y).comp k) ∈ S := by
    apply away_triangle; intro w e
    have eqn := (point_face (a := a) (b := b) (p := (along x y (k w).1,(k w).2)) e).2.2.1
    have v := (within lt.le (k w).1).2
    change along x y (k w).1=cutX g at eqn
    rw [eqn] at v
    exact (not_le_of_gt (cutX_bounds g).1) (v.trans le)
  have H (a b : Bool) : fill (chartSquare a b x y) ∈ S := by
    rw [fill_eq]
    exact S.sub_mem (hf a b _) (hf a b _)
  exact S.sub_mem (S.sub_mem (H _ _) (H _ _)) (S.sub_mem (H _ _) (H _ _))

private theorem previous_sweep {x y : Axis g} (P : Strips g x y) (le : y ≤ lastCut g) :
    sweepChain P ∈ away (X := X g) (interiorPoint g) 2 := by
  induction P with
  | start => exact Submodule.zero_mem _
  | appendGap p y lt gap ih => exact Submodule.add_mem _ (ih (lt.le.trans le)) (previous_strip lt le)
  | appendHole p y lt hole ih => exact Submodule.add_mem _ (ih (lt.le.trans le)) (previous_strip lt le)

/-- The one singular simplex of the fundamental chain whose interior contains
the specified point. -/
def distinguishedSimplex (g : ℕ) : C(Convexity.StdSimplex ℝ (Fin 3),surface g) :=
  (chartSquare true true (lastCut g) (rightTip g)).comp lowerParameter

theorem distinguished_hits (g : ℕ) : interiorPoint g ∈ Set.range (distinguishedSimplex g) := by
  have h : v₀ ≤ u₀ := by change (1/4:ℝ) ≤ 3/4; norm_num
  exact ⟨lowerPoint u₀ v₀ h,by change chartSquare true true (lastCut g) (rightTip g) (lowerParameter (lowerPoint u₀ v₀ h)) = _; rw [lower_coordinates]; rfl⟩

/-- Modulo the image of singular chains of the punctured surface, the
global cycle is exactly one positively oriented singular 2-simplex. -/
theorem orientation_local (g : ℕ) :
    orientationChain g - triangleChain (X := X g) (distinguishedSimplex g) ∈ away (X := X g) (interiorPoint g) 2 := by
  let S := away (X := X g) (interiorPoint g) 2
  let Q := fun a b => chartSquare a b (lastCut g) (rightTip g)
  have upper (a b : Bool) : triangleChain ((Q a b).comp upperParameter) ∈ S := by
    apply away_triangle (X := X g) (p := interiorPoint g) ((Q a b).comp upperParameter)
    intro w e
    have eqn := (last_hit (g := g) (a := a) (b := b) (u := upperParameter w) e).2.2
    have ne := upper_order w
    rw [eqn] at ne; change (3/4:ℝ) ≤ 1/4 at ne; norm_num at ne
  have off (a b : Bool) (H : ¬ (a=true ∧ b=true)) : fill (Q a b) ∈ S := by
    rw [fill_eq]
    exact S.sub_mem (away_triangle (X := X g) (p := interiorPoint g) ((Q a b).comp lowerParameter) (fun w e => H ⟨(last_hit (g := g) (a := a) (b := b) (u := lowerParameter w) e).1,(last_hit (g := g) (a := a) (b := b) (u := lowerParameter w) e).2.1⟩)) (upper a b)
  have prev := previous_sweep (beforeLast g) le_rfl
  have bb := upper true true
  have ff := off false false (by decide)
  have ft := off false true (by decide)
  have tf := off true false (by decide)
  change sweepChain (beforeLast g) + ((fill (Q false false)-fill (Q false true))-
      (fill (Q true false)-fill (Q true true))) - triangleChain ((Q true true).comp lowerParameter) ∈ S
  rw [fill_eq (Q true true)]
  convert S.sub_mem (S.sub_mem (S.add_mem prev (S.sub_mem ff ft)) tf) bb using 1 <;> abel


theorem distinguished_fiber (g : ℕ) (w : Convexity.StdSimplex ℝ (Fin 3)) :
    distinguishedSimplex g w=interiorPoint g ↔ w=lowerPoint u₀ v₀ (by change (1/4:ℝ)≤3/4; norm_num) := by
  constructor
  · intro h
    apply lower_injective
    rw [lower_coordinates]
    exact (last_hit (g := g) (a := true) (b := true) (u := lowerParameter w) h).2.2
  · rintro rfl
    change chartSquare true true (lastCut g) (rightTip g) (lowerParameter (lowerPoint _ _ _)) = _
    rw [lower_coordinates]; rfl

/-- The isolated simplex is a relative cycle for the actual punctured pair. -/
theorem distinguished_boundary (g : ℕ) : (chains (X g)).d 2 1 (triangleChain (X := X g) (distinguishedSimplex g))
    ∈ away (X := X g) (interiorPoint g) 1 := by
  have h := boundary_away (X := X g) (interiorPoint g) (orientation_local g)
  rw [map_sub,orientationChain_cycle,zero_sub] at h
  exact (Submodule.neg_mem_iff _).mp h

/-- At the chain level, the image in the relative chain group is primitive.
The coefficient is defined on all singular chains and vanishes on the full
submodule of chains from the punctured surface. -/
theorem local_incidence (g : ℕ) :
    incidence (X := X g) (interiorPoint g) (orientationChain g) = 1 := by
  classical
  have h := incidence_away (X := X g) (interiorPoint g) (orientation_local g)
  rw [map_sub,sub_eq_zero] at h
  rw [h,incidence_simplex,if_pos (distinguished_hits g)]

end EmbeddedSurfaces.Geometry.Seed.Faces
