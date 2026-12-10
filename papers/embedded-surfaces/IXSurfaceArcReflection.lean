import VIIIPairedCollars
import VIIIRelativeSurface
import Batteries.Tactic.OpenPrivate

/-! A closed subarc of either bank can be reversed by a degree minus one
circle map swapping its endpoints, in its actual ribbon coordinates. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
open RimIncidence SurfaceBanks
open private degree_congr from VIIIBoundaryClassification
open private power_degree from VIIIBoundaryInterpolation

abbrev Width := Set.Icc (-1:ℝ) 1
def lo : Width := ⟨-1,by norm_num⟩
def hi : Width := ⟨1,by norm_num⟩

def mirror (a b : Circle) : Circle ≃ₜ Circle := (Homeomorph.inv Circle).trans (Homeomorph.mulLeft (a*b))
theorem mirror_degree (a b : Circle) : signedDegree (mirror a b:C(_,_))=.ofAdd (-1) := by
  let p:=PathConnectedSpace.somePath (a*b) 1
  let H : (mirror a b:C(Circle,Circle)).Homotopy (MeridianBoundary.Normalized.powerCircle (-1)) := {
    toFun v:=p v.1*v.2⁻¹
    continuous_toFun:=by fun_prop
    map_zero_left:=by intro x; simp [mirror]
    map_one_left:=by intro x; simp [MeridianBoundary.Normalized.powerCircle] }
  exact (degree_congr ⟨H⟩).trans (power_degree (-1))

private def wrap (t : ℝ):Circle:=angleEquiv (t:AddCircle (1:ℝ))
private theorem wrap_turn (a b c : ℝ) : wrap (a+b-c)=mirror (wrap a) (wrap b) (wrap c) := by
  change wrap _=wrap a*wrap b*(wrap c)⁻¹
  simp only [wrap,angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  simp [mul_add,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg]

theorem arc (f : C(ℝ,Circle)) (inj : Injective f) :
    ∃ u : Width ≃ₜ Width, StrictAnti u ∧ u lo=hi ∧ u hi=lo ∧
      ∀ s : Width,f (u s).val=mirror (f (-1)) (f 1) (f s.val) := by
  let c : C(ℝ, AddCircle (1:ℝ)):=(angleEquiv.symm:C(_,_)).comp f
  obtain ⟨a,ha⟩:=QuotientAddGroup.mk_surjective (c 0)
  obtain ⟨L,⟨_,cl⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts c 0 a ha
  have lc (t : ℝ) : wrap (L t)=f t:= by
    change angleEquiv ((L t:ℝ):AddCircle (1:ℝ))=f t
    rw [show ((L t : ℝ):AddCircle (1:ℝ))=c t from congrFun cl t]
    exact angleEquiv.apply_symm_apply _
  have li : Injective L:=fun x y h=>inj ((lc x).symm.trans ((congrArg wrap h).trans (lc y)))
  let z : C(Width,ℝ):=L.restrict _
  have ez : IsEmbedding z := (z.continuous.isClosedEmbedding (li.comp Subtype.val_injective)).isEmbedding
  let e:=ez.toHomeomorph
  let rev : ℝ ≃ₜ ℝ:=(Homeomorph.neg ℝ).trans (Homeomorph.addLeft (L (-1)+L 1))
  have form (t : ℝ): rev t = L (-1)+L 1-t:=rfl
  have symm (t : ℝ) : rev (rev t)=t:=by simp only [form]; ring
  have in_range (s : Width) : rev (z s)∈range z := by
    let : PreconnectedSpace Width:=Subtype.preconnectedSpace isPreconnected_Icc
    have pre:=(isPreconnected_range z.continuous).ordConnected
    have left : L (-1)∈range z:=⟨lo,rfl⟩
    have right : L 1∈range z:=⟨hi,rfl⟩
    change L (-1)+L 1-L s.val∈range z
    rcases L.continuous.strictMono_of_inj li with asc|desc
    · exact pre.out left right ⟨by linarith [asc.monotone s.property.2], by linarith [asc.monotone s.property.1]⟩
    · exact pre.out right left ⟨by linarith [desc.antitone s.property.1], by linarith [desc.antitone s.property.2]⟩
  let v : range z ≃ₜ range z:=rev.subtype (fun x=> by
    constructor
    · rintro ⟨s,rfl⟩; exact in_range s
    · rintro ⟨s,he⟩; rw [←symm x,←he]; exact in_range s)
  let u:= (e.trans v).trans e.symm
  have val (s : Width) : L (u s).val = L (-1)+L 1-L s.val := by
    exact congrArg Subtype.val (e.apply_symm_apply (v (e s)))
  refine ⟨u,?_,Subtype.ext (li (by simpa [lo,hi] using val lo)),Subtype.ext (li (by simpa [lo,hi] using val hi)),?_⟩
  · intro x y xy
    have exy : x.val<y.val:=xy
    rcases L.continuous.strictMono_of_inj li with asc|desc
    · apply asc.lt_iff_lt.mp; rw [val,val]; linarith [asc exy]
    · apply desc.lt_iff_gt.mp; rw [val,val]; linarith [desc exy]
  · intro s
    rw [←lc, val,wrap_turn, lc, lc, lc]
end EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection.arc
