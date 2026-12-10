import ArcMarkedCircularInterval
import IntrinsicCoreLabels

/-! One-intersection representatives can be chosen with the first core
fixed pointwise as a subset and the sole hitting time equal to half. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels RimIncidence
variable {S : ClosedOriented 2} (A : Site S)
def mid : I := ⟨1/2,by norm_num,by norm_num⟩

private theorem turn_at_mid (t : I) : Cutoff.turn t=Cutoff.turn mid ↔ t=mid := by
  constructor
  · intro h
    obtain ⟨n,e⟩:=Circle.exp_eq_exp.mp h
    have z : (t:ℝ)=1/2+n := by
      apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
      calc 2*Real.pi*t.val=2*Real.pi*(1/2)+n*(2*Real.pi) := e
           _ = 2*Real.pi*(1/2+n) := by ring
    have lo : (-1:ℝ)<n:=by linarith [t.property.1]
    have hi : (n:ℝ)<1:=by linarith [t.property.2]
    have lower : (-1:ℤ)<n:=by exact_mod_cast lo
    have upper : n<1:=by exact_mod_cast hi
    obtain rfl : n=0:=by omega
    exact Subtype.ext (by simpa [mid] using z)
  · rintro rfl;rfl

private instance : Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem turn_surjects : Surjective Cutoff.turn := by
  intro z
  let q:=AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)
  let t : I:=⟨q.val,q.property.1,by simpa using q.property.2.le⟩
  have angle : angleEquiv ((t.val:ℝ) : AddCircle (1:ℝ))=Cutoff.turn t:=by
    simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Cutoff.turn]
  exact ⟨t,angle.symm.trans ((congrArg angleEquiv (AddCircle.coe_equivIco (a:=(0:ℝ)))).trans (angleEquiv.apply_symm_apply z))⟩

theorem single_hit {d : CurveClass S} (meet : MeetIn S A.coreCurve.cls d 1) :
    ∃ f : ParamCurve S, f.cls=d ∧ ∀t,traversal f.curve t∈ range (AnnularCut.core A.cylinder) ↔ t=mid := by
  obtain ⟨a,b,ha,hb,_,h⟩:=meet
  obtain ⟨x,hx⟩:=ncard_eq_one.mp h
  obtain ⟨e,ei,changed⟩:=(Quotient.exact ha : (circleSetoid S).r a A.coreCurve.image)
  let c:=move S e b
  have cls : curveClass S c=d := (show curveClass S b=curveClass S c from Quotient.sound ⟨e,ei,rfl⟩).symm.trans hb
  have eqn : range (AnnularCut.core A.cylinder) ∩ c.val={e.val x}:=by
    change A.coreCurve.image.val ∩ c.val=_
    rw [←changed]
    change e.val '' a.val ∩ e.val '' b.val=_
    rw [←image_inter e.val.injective,hx,image_singleton]
  obtain ⟨f,emb,rangeF⟩:=c.property
  have atX : e.val x∈range (AnnularCut.core A.cylinder) ∩ range f:= by rw [rangeF,eqn]; simp
  obtain ⟨z,ez⟩:=atX.2
  let rot:=Homeomorph.mulRight ((Cutoff.turn mid)⁻¹*z)
  let k:=f.comp (rot : C(Circle,Circle))
  let p : ParamCurve S:=⟨k,emb.comp rot.isEmbedding⟩
  have rangeP : range k= c.val:= by rw [show range k=range (f ∘ rot) from rfl,rot.surjective.range_comp,rangeF]
  have focus : k (Cutoff.turn mid)=e.val x:=by
    change f ((Cutoff.turn mid)*((Cutoff.turn mid)⁻¹*z))=_
    rw [mul_inv_cancel_left,ez]
  refine ⟨p,(congrArg (curveClass S) (show p.image=c from Subtype.ext rangeP)).trans cls,?_⟩
  intro t;constructor
  · intro ht
    have here : k (Cutoff.turn t)∈range (AnnularCut.core A.cylinder) ∩ c.val:=⟨ht,rangeP ▸ mem_range_self _⟩
    rw [eqn,mem_singleton_iff] at here
    exact (turn_at_mid t).mp (p.embedded.injective (here.trans focus.symm))
  · rintro rfl;exact focus.symm ▸ atX.1

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.single_hit
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.turn_surjects
