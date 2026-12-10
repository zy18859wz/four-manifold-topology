import MeridianVIIRadial
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! The restriction of the measured angle to the normalized section lifts
to the real line. Derived-valuedness applies before and after the arbitrary
ambient automorphism; a positive character detects exactly the fiber factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized
open RimIncidence Boundary
variable {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
variable (j : C(S × Circle,E)) (p : S)
variable (χ : Loops E (j (p,1)) →* Zc) (pos : χ (Boundary.meridian j p)=.ofAdd 1)
    (norm : (Boundary.sectionHom j p).range≤commutator _)
include pos norm in
theorem detect (g : Loops (S × Circle) (p,1)) :
    χ (onLoops j (p,1) g)=winding 1 ((product p (1:Circle) g).2) := by
  let sec := Arcs.sectionAt S 1
  let f := Boundary.fiber p
  let a := (product p (1:Circle) g).1
  let w := (product p (1:Circle) g).2
  have sec_eval (q : Loops S p) : product p (1:Circle) (onLoops sec p q)=(q,1) := by
    obtain ⟨⟨q⟩⟩:=q; induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  have fib_eval (q : Loops Circle 1) : product p (1:Circle) (onLoops f 1 q)=(1,q) := by
    obtain ⟨⟨q⟩⟩:=q; induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  let l : Loops (S × Circle) (p,1) := onLoops sec p a
  let z : Loops (S × Circle) (p,1) := onLoops f 1 w
  have split : g=l*z := by
    apply (product p (1:Circle)).injective
    rw [map_mul,show product p (1:Circle) l=_ from sec_eval a,show product p (1:Circle) z=_ from fib_eval w]; simp [a,w]
  have k : χ (onLoops j (p,1) (onLoops sec p a))=1 :=
    Group.Abelianization.commutator_le_ker χ (norm ⟨a,(onLoops_comp sec j p a)⟩)
  have wform : w=((winding 1).symm (.ofAdd 1)) ^ ((winding 1) w).toAdd := by
    apply (winding 1).injective
    rw [map_zpow,MulEquiv.apply_symm_apply]
    exact MonoidHom.apply_mint Zc (MonoidHom.id Zc) _
  have fiberValue : χ (onLoops j (p,1) (onLoops f 1 ((winding 1).symm (.ofAdd 1))))=Multiplicative.ofAdd (1:ℤ) :=
    (congrArg χ (onLoops_comp f j 1 _).symm).trans pos
  change χ (onLoops j (p,1) g)=(winding 1) w
  conv_lhs => rw [split,map_mul,map_mul,show χ (onLoops j (p,1) l)=1 from k,one_mul]; unfold z; rw [wform,map_zpow,map_zpow,map_zpow,fiberValue]
  exact (MonoidHom.apply_mint Zc (MonoidHom.id Zc) _).symm

private theorem follow {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} (a : Arrow y (f x)) (k : Loops X x) :
    onLoops g y (mapBasedLoops f a k)=mapBasedLoops (g.comp f) (a.map g) k := by
  rw [← Based.based_refl,Based.compose]; simp
private theorem precede {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {z : Z} (a : Arrow z (g (f x))) (k : Loops X x) :
    mapBasedLoops g a (onLoops f x k)=mapBasedLoops (g.comp f) a k := by
  rw [← Based.based_refl,Based.compose]; simp

variable (v : C(S × Circle,Circle)) (b : S ≃ₜ S) (δ : Arrow p (b p)) (A : E ≃ₜ E)
    (H : ((A : C(E,E)).comp j).Homotopy (j.comp (bundleMap b v)))
include pos norm δ H in
theorem section_lift [PathConnectedSpace S] [LocallyPathConnectedSpace S] :
    ∃ L : C(S,ℝ), ∀ s, Circle.exp (L s)=v (s,1) := by
  let sec := Arcs.sectionAt S 1
  let θ := v.comp sec
  let ζ := PathConnectedSpace.somePath (1:Circle) (v (p,1))
  let η := Path.Homotopic.prod δ (Path.Homotopic.Quotient.mk ζ)
  let F := bundleMap b v
  let a := η.map j ▷ (Path.Homotopic.Quotient.mk (H.evalAt (p,1))).symm
  let Φ := Based.equivalence A a
  have trivial (x : Loops S p) : onLoops θ p x=1 := by
    let u := onLoops sec p x
    let M := mapBasedLoops F η u
    have sq : Φ (onLoops j (p,1) u)=onLoops j (p,1) M := Based.square_map j A (p,1) F η H u
    have left : χ (Φ (onLoops j (p,1) u))=1 := Group.Abelianization.commutator_le_ker (χ.comp Φ.toMonoidHom)
      (norm ⟨x,onLoops_comp sec j p x⟩)
    have det := detect j p χ pos norm M
    rw [←sq,left] at det
    have z : onLoops (ContinuousMap.snd : C(S×Circle,Circle)) (p,1) M=1 :=
      (winding 1).injective (det.symm.trans (map_one (winding 1)).symm)
    change onLoops ContinuousMap.snd (p,(1:Circle)) (mapBasedLoops F η (onLoops sec p x))=1 at z
    rw [follow,precede,show η.map ContinuousMap.snd=.mk ζ from Path.Homotopic.projRight_prod ..] at z
    apply (Rim.RoofStep.rebase ζ).injective
    exact z.trans (map_one (Rim.RoofStep.rebase ζ)).symm
  have he : Circle.exp ((θ p):ℂ).arg=θ p := Circle.exp_arg _
  obtain ⟨L,hL,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f:=θ) (a₀:=p) he (by
      rintro _ ⟨x,rfl⟩
      have zero : FundamentalGroup.map θ p x=1 := congrArg MulOpposite.unop (trivial (MulOpposite.op x))
      rw [zero]; apply Subgroup.one_mem)
  exact ⟨L,fun s => congr_fun hL.2 s⟩

def pure (S : Type) [TopologicalSpace S] (n : ℤ) : C(S × Circle,Circle) := ⟨fun w => w.2 ^ n,by fun_prop⟩
include pos norm δ H in
theorem pure_power [LocallyCompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S] :
    ∃ n : ℤ, v.Homotopic (pure S n) := by
  obtain ⟨n,L,_,h⟩:=Angular.decompose v
  obtain ⟨t,ht⟩:=section_lift j p χ pos norm v b δ A H
  refine ⟨n,⟨{
    toFun := fun w => pure S n w.2 * Circle.exp ((1-w.1.val)*(t w.2.1+L w.2))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · rintro ⟨s,z⟩
    simpa [pure,Circle.exp_add,ht,mul_left_comm,mul_assoc,mul_comm] using (h s z).symm
  · intro w; simp
end EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.detect
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.section_lift
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.pure_power
