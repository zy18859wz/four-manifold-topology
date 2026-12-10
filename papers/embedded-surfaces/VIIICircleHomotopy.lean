import ArcMarkedMeetRepresentative
import EmbeddedSurfaces.Surface.LabelBasedIsotopy

/-! Descend a free homotopy between interval turns to a homotopy of
actual maps with domain the circle. This explicitly handles the reversed turn. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceHomotopy
open Labels LabelFreeLoops Rim RimIncidence
variable {Y : Type} [TopologicalSpace Y]

private instance : Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
private theorem turn_coe (t : I) : angleEquiv ((t.val:ℝ) : AddCircle (1:ℝ))=Cutoff.turn t := by
  simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Cutoff.turn]

private theorem factors (p : FreeLoop Y) : FactorsThrough p.val Cutoff.turn.toContinuousMap := by
  let time (z : Circle) : I :=
    ⟨(AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)).val,(AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)).property.1,
      by simpa using (AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)).property.2.le⟩
  have pre (t : I) (ht : t≠1) : time (Cutoff.turn t)=t := by
    apply Subtype.ext
    change (AddCircle.equivIco 1 0 (angleEquiv.symm (Cutoff.turn t))).val=t.val
    rw [←turn_coe,Homeomorph.symm_apply_apply]
    apply AddCircle.equivIco_coe_of_mem
    exact ⟨t.property.1,by simpa using lt_of_le_of_ne t.property.2 (fun h=>ht (Subtype.ext h))⟩
  have rep (t : I) : p.val t=p.val (time (Cutoff.turn t)) := by
    by_cases h : t=1
    · subst t
      rw [show Cutoff.turn 1=Cutoff.turn 0 from Cutoff.turn.target.trans Cutoff.turn.source.symm,pre 0 zero_ne_one]
      exact p.property.symm
    · rw [pre t h]
  intro t u eqn
  exact (rep t).trans ((congrArg (fun z=>p.val (time z)) eqn).trans (rep u).symm)

private theorem descend (f g : C(Circle,Y))
    (H : Path (forget (Cutoff.turn.map f.continuous)) (forget (Cutoff.turn.map g.continuous))) :
    f.Homotopic g := by
  let π : C(I×I,I×Circle):=ContinuousMap.fst.prodMk (Cutoff.turn.toContinuousMap.comp .snd)
  have onto : Surjective π := fun ⟨t,z⟩=>by
    obtain ⟨u,rfl⟩:=History.ArcMarked.turn_surjects z
    exact ⟨(t,u),rfl⟩
  have quotient:=IsQuotientMap.of_surjective_continuous onto π.continuous
  let h : C(I×I,Y):=⟨fun v=>(H v.1).val v.2,continuous_eval.comp
    (((continuous_subtype_val.comp H.continuous).comp continuous_fst).prodMk continuous_snd)⟩
  have fac : FactorsThrough h π := by
    rintro ⟨a,t⟩ ⟨b,u⟩ e
    obtain rfl : a=b := congrArg Prod.fst e
    exact factors (H a) (congrArg Prod.snd e)
  let F:=quotient.lift h fac
  have ev (t u : I) : F (t,Cutoff.turn u)=(H t).val u :=
    congrArg (fun k : C(I×I,Y)=>k (t,u)) (quotient.lift_comp h fac)
  refine ⟨⟨F,?_,?_⟩⟩
  · intro z
    obtain ⟨u,rfl⟩:=History.ArcMarked.turn_surjects z
    exact (ev 0 u).trans (congrArg (fun p : FreeLoop Y=>p.val u) H.source)
  · intro z
    obtain ⟨u,rfl⟩:=History.ArcMarked.turn_surjects z
    exact (ev 1 u).trans (congrArg (fun p : FreeLoop Y=>p.val u) H.target)

variable {S : ClosedOriented 2}
def reverse : C(Circle,Circle):=⟨(·⁻¹),continuous_inv⟩

private theorem reverse_turn (u : I) : Cutoff.turn (unitInterval.symm u)=reverse (Cutoff.turn u) := by
  change Circle.exp (2*Real.pi*(1-u.val))=(Circle.exp (2*Real.pi*u.val))⁻¹
  rw [show 2*Real.pi*(1-u.val)=2*Real.pi+ -(2*Real.pi*u.val) by ring,Circle.exp_add,Circle.exp_two_pi,one_mul,Circle.exp_neg]

private theorem is_turn (a : ParamCurve S) : a.turn=.mk (Cutoff.turn.map a.curve.continuous) := by
  unfold ParamCurve.turn
  rw [show ((winding (1:Circle)).symm (.ofAdd 1))=toLoop (.mk Cutoff.turn) from
    ((winding (1:Circle)).symm_apply_eq).mpr Cutoff.winding_turn.symm]
  rfl

/-- The two algebraic free-class alternatives give homotopies of the actual
circle maps, with inversion of the second parameter in the negative case. -/
theorem homotopic_maps (a b : ParamCurve S)
    (h : freeClass a.turn=freeClass b.turn ∨ freeClass a.turn=freeClass b.turn.symm) :
    a.curve.Homotopic b.curve ∨ a.curve.Homotopic (b.curve.comp reverse) := by
  rw [is_turn a,is_turn b] at h
  rcases h with e|e
  · left
    obtain ⟨p⟩:=Quotient.exact e
    exact descend a.curve b.curve p
  · right
    obtain ⟨p⟩:=Quotient.exact e
    apply descend _ _
    refine p.cast rfl ?_
    apply Subtype.ext
    ext t
    change b.curve (reverse (Cutoff.turn t))=b.curve (Cutoff.turn (unitInterval.symm t))
    rw [reverse_turn]

/-- Baer's free-homotopy to ambient-isotopy theorem, stated for literal
unbased circle maps. Reversing either parametrization is unnecessary in
this hypothesis. -/
def Baer (S : ClosedOriented 2) : Prop :=
  ∀ a b : ParamCurve S,Nonseparating S b.cls → a.curve.Homotopic b.curve →
    ∃ J : Family (positive S), J.atTime 0=1 ∧
      (J.atTime 1).val '' range a.curve=range b.curve

theorem simple_isotopy (baer : Baer S) : SimpleIsotopy S := by
  intro a b ns alt
  obtain same|neg:=homotopic_maps a b alt
  · obtain ⟨J,h₀,h₁⟩:=baer a b ns same
    exact (curveClass_eq_iff S a.image b.image).mpr ⟨J,h₀,Subtype.ext h₁⟩
  · let invH:Circle ≃ₜ Circle:=Homeomorph.inv Circle
    let r : ParamCurve S:=⟨b.curve.comp reverse,b.embedded.comp invH.isEmbedding⟩
    have imageR : r.image=b.image := by
      apply Subtype.ext
      change range (b.curve ∘ invH)=range b.curve
      exact invH.surjective.range_comp _
    have cl : r.cls=b.cls := congrArg (curveClass S) imageR
    obtain ⟨J,h₀,h₁⟩:=baer a r (cl ▸ ns) neg
    exact ((curveClass_eq_iff S a.image r.image).mpr ⟨J,h₀,Subtype.ext h₁⟩).trans cl

end EmbeddedSurfaces.Geometry.SurfaceHomotopy
#print axioms EmbeddedSurfaces.Geometry.SurfaceHomotopy.homotopic_maps
#print axioms EmbeddedSurfaces.Geometry.SurfaceHomotopy.simple_isotopy
