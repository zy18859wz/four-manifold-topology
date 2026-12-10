import MeridianVIISection
import MeridianVIIPolarSign

/-! Compute the signed power carried by the ambient exterior automorphism at
a common basing, using the winding of the explicitly parametrized normal turn. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized
open RimIncidence Boundary
def powerCircle (n : ℤ) : C(Circle,Circle) := ⟨fun z => z^n,by fun_prop⟩
def powerTurn (n : ℤ) : Path (1:Circle) 1 where
  toFun t := Circle.exp (2*Real.pi*(n*t.val))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_two_pi_mul_int]

theorem winding_powerTurn (n : ℤ) : winding (1:Circle) (toLoop (.mk (powerTurn n)))=.ofAdd n := by
  let γ := (powerTurn n).map angleEquiv.symm.continuous
  let f : C(unitInterval,ℝ) := ⟨fun t => n*t.val,by fun_prop⟩
  have he : (fun x : ℝ => (x : AddCircle (1:ℝ))) ∘ f=γ := by
    funext t
    apply angleEquiv.injective
    change angleEquiv ((n*t.val : ℝ):AddCircle (1:ℝ))=angleEquiv (angleEquiv.symm (powerTurn n t))
    rw [Homeomorph.apply_symm_apply]
    simp only [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,powerTurn]
    simp
  have eqn := AddCircle.windingNumber_eq_div γ f he
  change AddCircle.windingNumber (.of (.mk γ))=n
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)):ℝ)=n by simpa [f] using eqn)

private theorem eqwhisk {X : Type} [TopologicalSpace X] {x y : X} (h : x=y) (q : Path x x) :
    let a := (Path.Homotopic.Quotient.refl y).cast rfl h
    a ▷ (.mk q) ▷ a.symm = .mk (q.cast h.symm h.symm) := by
  subst x; simp

def powerWhisker (n : ℤ) : Arrow 1 (powerCircle n 1) :=
  (Path.Homotopic.Quotient.refl (1:Circle)).cast rfl (one_zpow n)
theorem degree (n : ℤ) :
    winding (1:Circle) (mapBasedLoops (powerCircle n) (powerWhisker n)
      ((winding 1).symm (.ofAdd 1)))=.ofAdd n := by
  rw [←Rim.Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  apply Eq.trans _ (winding_powerTurn n)
  apply congrArg (winding (1:Circle))
  apply toPathClass_injective
  change powerWhisker n ▷ .mk (Rim.Cutoff.turn.map (powerCircle n).continuous) ▷ (powerWhisker n).symm = .mk (powerTurn n)
  rw [show powerWhisker n ▷ .mk (Rim.Cutoff.turn.map (powerCircle n).continuous) ▷ (powerWhisker n).symm = _
    from eqwhisk (one_zpow n) (Rim.Cutoff.turn.map (powerCircle n).continuous)]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext; funext t
  change (Circle.exp (2*Real.pi*t.val))^n=Circle.exp (2*Real.pi*(n*t.val))
  rw [←Circle.exp_intCast_mul]; congr 1; ring

private theorem unit_character {G : Type} [Group G] (e : Group.Abelianization G ≃* Zc)
    (m : G) (hm : e (Group.Abelianization.of m)=.ofAdd 1) (φ : G ≃* G) {n : ℤ}
    (hn : e (Group.Abelianization.of (φ m))=.ofAdd n) : n=1 ∨ n= -1 := by
  let W := e.symm.trans (φ.abelianizationCongr.trans e)
  have val : W (.ofAdd 1)=.ofAdd n := by
    rw [←hm]
    change e (φ.abelianizationCongr (e.symm (e (Group.Abelianization.of m))))=_
    rw [e.symm_apply_apply]; exact hn
  obtain ⟨a,ha⟩:=W.surjective (.ofAdd 1)
  have eqn : W a=W (.ofAdd 1)^a.toAdd := MonoidHom.apply_mint Zc W.toMonoidHom a
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=a.toAdd)
  rw [val,ha] at eqn
  simpa [mul_comm] using congrArg Multiplicative.toAdd eqn.symm

variable {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
variable (j : C(S × Circle,E)) (p : S)
variable (e : Group.Abelianization (Loops E (j (p,1))) ≃* Zc)
   (pos : e (Group.Abelianization.of (Boundary.meridian j p))=.ofAdd 1)
   (norm : (sectionHom j p).range≤commutator _)
variable (b : S ≃ₜ S) (δ : Arrow p (b p)) (A : E ≃ₜ E)
include pos norm δ in
theorem pure_unit (n : ℤ) (H : ((A : C(E,E)).comp j).Homotopy (j.comp (bundleMap b (pure S n)))) :
    n=1 ∨ n= -1 := by
  let χ := e.toMonoidHom.comp Group.Abelianization.of
  let F := bundleMap b (pure S n)
  let η : Arrow (p,(1:Circle)) (F (p,1)) := Path.Homotopic.prod δ (powerWhisker n)
  let a := η.map j ▷ (Path.Homotopic.Quotient.mk (H.evalAt (p,1))).symm
  let Φ := Based.equivalence A a
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  let f := Boundary.fiber p
  let u : Loops (S×Circle) (p,1) := onLoops f 1 w
  let M := mapBasedLoops F η u
  have sq : Φ (onLoops j (p,1) u)=onLoops j (p,1) M := Based.square_map j A (p,1) F η H u
  have d := detect j p χ pos norm M
  have m : (onLoops j (p,1) u)=Boundary.meridian j p := (onLoops_comp f j 1 w).symm
  rw [←sq,m] at d
  apply unit_character e _ pos Φ
  refine d.trans ?_
  change winding 1 (onLoops ContinuousMap.snd (p,(1:Circle)) (mapBasedLoops F η (onLoops f 1 w)))=_
  have follow {Y Z R : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace R]
    (f : C(Y,Z)) (g : C(Z,R)) {x : Y} {y : Z} (a : Arrow y (f x)) (k : Loops Y x) :
    onLoops g y (mapBasedLoops f a k)=mapBasedLoops (g.comp f) (a.map g) k := by
    rw [←Based.based_refl,Based.compose]; simp
  have precede {Y Z R : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace R]
    (f : C(Y,Z)) (g : C(Z,R)) {x : Y} {z : R} (a : Arrow z (g (f x))) (k : Loops Y x) :
    mapBasedLoops g a (onLoops f x k)=mapBasedLoops (g.comp f) a k := by
    rw [←Based.based_refl,Based.compose]; simp
  rw [follow]
  apply Eq.trans (congrArg (winding 1) (precede f (ContinuousMap.snd.comp F) _ w))
  rw [show η.map ContinuousMap.snd=powerWhisker n from Path.Homotopic.projRight_prod ..]
  exact degree n
end EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.winding_powerTurn
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.degree
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Normalized.pure_unit
