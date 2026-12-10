import EmbeddedSurfaces.Geometry.SeedFirstEvenSurface
import EmbeddedSurfaces.Geometry.SeedHalfStrip

/-! Exact parallelograms thickening the two legs of an even through-port
chord. A positive translation of the first leg corresponds to a negative
translation of its partner in the reversed port coordinates. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRibbon
open ProductMarking HeightBall FirstChords FirstOddCut PolygonTransport FirstEvenLines
variable {g : ℕ}
def w (g : ℕ) : ℝ := 1/(32*radius g)
theorem w_pos : 0<w g := by unfold w; positivity [radius_pos g]
theorem w_small : w g < 1/16 := by
  apply (div_lt_iff₀ (show 0<32*radius g by positivity [radius_pos g])).mpr
  unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) g]
def delta (g : ℕ) (s : unitInterval) := (2*s.val-1)*w g
theorem bound (s : unitInterval) : |delta g s|≤w g := by
  rw [delta,abs_mul,abs_of_pos w_pos]
  simpa using mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [s.property.1],by linarith [s.property.2]⟩ :
    |2*s.val-1|≤1) (w_pos (g:=g)).le

def center (b : Bool) : unitInterval := if b then half else ⟨1/4,by constructor <;> norm_num⟩
def endpoint (g : ℕ) (b : Bool) (s : unitInterval) : unitInterval :=
  ⟨if b then (1/2)-delta g s else (1/4)+delta g s,by
    have h:=abs_le.mp (bound (g:=g) s); have k := w_small (g:=g)
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith [h.1,h.2]⟩
def bankTime (s : unitInterval) : unitInterval := ⟨1/4+s.val/2,by constructor <;> linarith [s.property.1,s.property.2]⟩

theorem end_cont (b : Bool) : Continuous (endpoint g b) := by
  cases b <;> apply Continuous.subtype_mk <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> unfold delta <;> fun_prop
theorem bank_cont : Continuous bankTime := by apply Continuous.subtype_mk; fun_prop
theorem end_half (b : Bool) : endpoint g b half=center b := by cases b <;> apply Subtype.ext <;> simp [endpoint,half,center,delta] <;> ring
theorem bank_half : bankTime half=half := Subtype.ext (by change (1/4:ℝ)+(1/2)/2=1/2; ring)

def line (i : Fin g) (b : Bool) (t s : unitInterval) :=
  segment (southAt (endpoint g b s)) (port i b (bankTime s)) t
theorem line_values (i : Fin g) (b : Bool) (t s : unitInterval) :
    (line i b t s).val=((1-t.val)*(endpoint g b s).val+t.val*(port i b (bankTime s)).val.1,2*t.val-1) := by
  change AffineMap.lineMap _ _ t.val=_
  rw [AffineMap.lineMap_apply_module]
  exact Prod.ext rfl (by change (1-t.val)*(-1)+t.val*1=2*t.val-1; ring)
theorem line_cont (i : Fin g) (b : Bool) : Continuous (fun q : unitInterval×unitInterval => line i b q.1 q.2) := by
  apply continuous_induced_rng.mpr
  have he : (Subtype.val ∘ (fun q : unitInterval×unitInterval => line i b q.1 q.2))=
    (fun q => ((1-q.1.val)*(endpoint g b q.2).val+q.1.val*(port i b (bankTime q.2)).val.1,2*q.1.val-1)) := funext (fun _ => line_values ..)
  rw [he]
  have e : Continuous (fun q : unitInterval×unitInterval => endpoint g b q.2) := (end_cont b).comp continuous_snd
  have k : Continuous (fun q : unitInterval×unitInterval => port i b (bankTime q.2)) := (port i b).continuous.comp (bank_cont.comp continuous_snd)
  fun_prop
theorem line_zero (i : Fin g) (b : Bool) (s) : line i b 0 s=southAt (endpoint g b s) := Path.source _
theorem line_one (i : Fin g) (b : Bool) (s) : line i b 1 s=port i b (bankTime s) := Path.target _
theorem line_half (i : Fin g) (b : Bool) (t) : line i b t half=segment (southAt (center b)) (port i b half) t := by
  unfold line; rw [end_half,bank_half]

theorem line_diff (i : Fin g) (b : Bool) (t s : unitInterval) :
    diff (center b) i b (line i b t s).val=(if b then -delta g s else delta g s) := by
  rw [line_values]; unfold diff arm
  have den:16*radius g≠0 := (mul_pos (by norm_num) (radius_pos g)).ne'
  have den':32*radius g≠0 := (mul_pos (by norm_num) (radius_pos g)).ne'
  cases b
  · change (1-t.val)*(1/4+delta g s)+t.val*(((position (slot i false):ℝ)-1+2*(1/4+s.val/2))/(16*radius g))-
      ((1-(2*t.val-1+1)/2)*(1/4)+((2*t.val-1+1)/2)*(((position (slot i false):ℝ)-1+2*(1/2))/(16*radius g)))=delta g s
    unfold delta w; field_simp; ring
  · change (1-t.val)*(1/2-delta g s)+t.val*(((position (slot i true):ℝ)-1+2*(1-(1/4+s.val/2)))/(16*radius g))-
      ((1-(2*t.val-1+1)/2)*(1/2)+((2*t.val-1+1)/2)*(((position (slot i true):ℝ)-1+2*(1-1/2))/(16*radius g)))= -delta g s
    unfold delta w; field_simp; ring

theorem line_separated (i : Fin g) (t s v : unitInterval) :
    (line i false t s).val.1 < (line i true t v).val.1 := by
  rw [line_values,line_values]
  have er : (endpoint g false s).val<(endpoint g true v).val := by
    change 1/4+delta g s<1/2-delta g v
    linarith [(abs_le.mp (bound (g:=g) s)).2,(abs_le.mp (bound (g:=g) v)).2,w_small (g:=g)]
  have pr : (port i false (bankTime s)).val.1<(port i true (bankTime v)).val.1 := by
    have slots : slot i false<slot i true := by unfold slot; simp only [Bool.false_eq_true,ite_false,ite_true]; split_ifs <;> omega
    have sep : (position (slot i false):ℝ)+10≤position (slot i true) := by exact_mod_cast position_gap slots
    apply (mul_lt_mul_iff_left₀ (show 0<16*radius g from mul_pos (by norm_num) (radius_pos g))).mp
    linarith [(PageGaps.port_bounds i false (bankTime s)).2,(PageGaps.port_bounds i true (bankTime v)).1]
  by_cases h : t=1
  · subst t; simpa using pr
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left er (sub_pos.mpr (lt_of_le_of_ne t.property.2 (fun e => h (Subtype.ext e)))))
      (mul_le_mul_of_nonneg_left pr.le t.property.1)

theorem coordinate (i : Fin g) {b c : Bool} {t s u v : unitInterval}
    (e : quotient g (line i b t s)=quotient g (line i c u v)) : t=u ∧ s=v := by
  rcases Quotient.exact e with same|⟨j,k,p,eb,ec⟩
  · have y:=congrArg (fun z : Square => z.val.2) same
    rw [line_values,line_values] at y
    have tu:t=u:=Subtype.ext (by dsimp only at y; linarith)
    subst u
    have bc : b=c := by
      by_contra ne
      have x:=congrArg (fun z : Square => z.val.1) same
      cases b <;> cases c
      · exact ne rfl
      · exact (line_separated i t s v).ne x
      · exact (line_separated i t v s).ne x.symm
      · exact ne rfl
    subst c
    have f:=congrArg (fun z : Square => diff (center b) i b z.val) same
    rw [line_diff,line_diff] at f
    have ds : delta g s=delta g v := by cases b <;> simpa using f
    have eq := mul_right_cancel₀ (w_pos (g:=g)).ne' ds
    exact ⟨rfl,Subtype.ext (by linarith)⟩
  · have one (q : Fin g) (a : Bool) (θ h : unitInterval) (i' : Fin g) (b' : Bool) (p' : unitInterval)
        (e' : line q a θ h=port i' b' p') : θ=1 := by
      have y:=congrArg (fun z : Square => z.val.2) e'; rw [line_values] at y
      change 2*θ.val-1=1 at y; exact Subtype.ext (by change θ.val=1; linarith)
    obtain rfl:=one _ _ _ _ _ _ _ eb; obtain rfl:=one _ _ _ _ _ _ _ ec
    rw [line_one] at eb ec
    have y := (port_unique eb).2.2.trans (port_unique ec).2.2.symm
    have val:=congrArg Subtype.val y; change 1/4+s.val/2=1/4+v.val/2 at val
    exact ⟨rfl,Subtype.ext (by linarith)⟩
end EmbeddedSurfaces.Geometry.Seed.EvenRibbon
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.line_diff
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.coordinate
