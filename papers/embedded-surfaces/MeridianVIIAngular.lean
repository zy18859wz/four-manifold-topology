import MeridianVIIGerm
import EmbeddedSurfaces.Topology.FourEdgeCircle

/-! A continuous family of circle maps has one signed degree over a connected
base. The residual after removing its value at angle one and the degree power
has an actual continuous real logarithm on the whole product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.MeridianBoundary.Angular
open RimIncidence
variable {S : Type} [TopologicalSpace S] [LocallyCompactSpace S] [ConnectedSpace S]
variable (v : C(S × Circle,Circle))

private theorem clock (t : unitInterval) : angleEquiv.symm (Rim.Cutoff.turn t)=(t.val : AddCircle (1:ℝ)) := by
  apply angleEquiv.injective
  rw [Homeomorph.apply_symm_apply]
  simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Rim.Cutoff.turn]

private theorem onto : Surjective Rim.Cutoff.turn := by
  intro z
  let q := AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)
  let t : unitInterval := ⟨q.val,q.property.1,by simpa [q] using q.property.2.le⟩
  refine ⟨t,angleEquiv.symm.injective ?_⟩
  rw [clock]
  change ((q.val : ℝ) : AddCircle (1:ℝ)) = angleEquiv.symm z
  exact AddCircle.coe_equivIco (a:=0) (p:=(1:ℝ)) (y:=angleEquiv.symm z)

/-- Exact decomposition of the angular map, including a continuous real-valued
error, normalized to zero on the one-section. -/
theorem decompose : ∃ (n : ℤ) (L : C(S × Circle,ℝ)),
    (∀ s, L (s,1)=0) ∧
    ∀ s z, v (s,z)=v (s,1) * z ^ n * Circle.exp (L (s,z)) := by
  let U : C(unitInterval × S,Circle) := ⟨fun w => v (w.2,Rim.Cutoff.turn w.1) / v (w.2,1),by
    have h := Rim.Cutoff.turn.continuous
    fun_prop⟩
  have base (s : S) : U (0,s)=Circle.exp ((ContinuousMap.const S 0) s) := by simp [U]
  let f := Circle.isCoveringMap_exp.liftHomotopy U (ContinuousMap.const S 0) base
  have start (s : S) : f (0,s)=0 := Circle.isCoveringMap_exp.liftHomotopy_zero .. 
  have expf (t : unitInterval) (s : S) : Circle.exp (f (t,s))=v (s,Rim.Cutoff.turn t)/v (s,1) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts U _ base) (t,s)
  let fiber := Circle.exp ⁻¹' {(1:Circle)}
  have endpoint (s : S) : f (1,s)∈fiber := by
    change Circle.exp (f (1,s))=1
    simp [expf]
  let endMap : C(S,ℝ) := ⟨fun s => f (1,s),by fun_prop⟩
  let _ : DiscreteTopology ↥fiber := (Circle.isCoveringMap_exp (1:Circle)).discreteTopology_fiber
  let h : C(S,↥fiber) := ⟨fun s => ⟨endMap s,endpoint s⟩,endMap.continuous.subtype_mk _⟩
  let s₀ := Classical.arbitrary S
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp (endpoint s₀)
  have ends (s : S) : f (1,s)=n*(2*Real.pi) :=
    (congrArg Subtype.val (h.continuous.isConst_of_preconnectedSpace s s₀)).trans hn
  let P : C(unitInterval × S,ℝ) := ⟨fun w => f w-w.1.val*(n*(2*Real.pi)),by fun_prop⟩
  let loop : Path (0 : C(S,ℝ)) 0 := {
    toFun := P.curry
    continuous_toFun := P.curry.continuous
    source' := by ext s; simp [P,start]
    target' := by ext s; simp [P,ends] }
  let E := (FourEdgeCircle.turn loop).comp (angleEquiv.symm : C(Circle,AddCircle (1:ℝ)))
  let L : C(S × Circle,ℝ) := E.uncurry.comp (Homeomorph.prodComm S Circle : C(S × Circle,Circle × S))
  have atTime (s : S) (t : unitInterval) : L (s,Rim.Cutoff.turn t)=f (t,s)-t.val*(n*(2*Real.pi)) := by
    change (FourEdgeCircle.turn loop (angleEquiv.symm (Rim.Cutoff.turn t))) s=_
    rw [clock,FourEdgeCircle.turn_at]
    rfl
  refine ⟨n,L,fun s => ?_,fun s z => ?_⟩
  · simpa [start] using atTime s 0
  · obtain ⟨t,rfl⟩ := onto z
    rw [atTime,Circle.exp_sub,expf]
    have e : Circle.exp (t.val*(n*(2*Real.pi))) = Rim.Cutoff.turn t ^ n := by
      rw [show t.val*(n*(2*Real.pi))=(n:ℝ)*(2*Real.pi*t.val) by ring,Circle.exp_intCast_mul]
      rfl
    rw [e]
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

/-- The normal form retains the measured rotation of the section. -/
def powerMap (n : ℤ) : C(S × Circle,Circle) := ⟨fun p => v (p.1,1)*p.2^n,by fun_prop⟩

theorem to_power : ∃ n : ℤ, v.Homotopic (powerMap v n) := by
  obtain ⟨n,L,_,h⟩ := decompose v
  refine ⟨n,⟨{
    toFun := fun w => powerMap v n w.2 * Circle.exp ((1-w.1.val)*L w.2)
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · rintro ⟨s,z⟩
    simpa [powerMap] using (h s z).symm
  · intro p; simp

end EmbeddedSurfaces.Geometry.MeridianBoundary.Angular
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Angular.decompose
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Angular.to_power
