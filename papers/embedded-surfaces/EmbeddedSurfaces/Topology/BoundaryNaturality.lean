import EmbeddedSurfaces.Topology.BasedNaturality
import EmbeddedSurfaces.Algebra.Normalization

/-! Normalization at the level of maps of topological spaces. A homotopy of
peripheral maps to an oriented product bundle map suffices, with no choice
of exterior basing, conjugator, meridian equation or section discrepancy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Boundary
open OAI.AlgebraicTopology.VanKampen RimIncidence
open scoped OAI.AlgebraicTopology.VanKampen
variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]

private theorem follow {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} (a : Arrow y (f x)) (k : Loops X x) :
    onLoops g y (mapBasedLoops f a k) = mapBasedLoops (g.comp f) (a.map g) k := by
  rw [← Based.based_refl,Based.compose]; simp

private theorem precede {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {z : Z} (a : Arrow z (g (f x))) (k : Loops X x) :
    mapBasedLoops g a (onLoops f x k) = mapBasedLoops (g.comp f) a k := by
  rw [← Based.based_refl,Based.compose]; simp

def twist (b : S ≃ₜ S) (θ : C(S,Circle)) : (S × Circle) ≃ₜ (S × Circle) where
  toFun u := (b u.1,θ u.1 * u.2)
  invFun u := (b.symm u.1,(θ (b.symm u.1))⁻¹ * u.2)
  left_inv u := by simp
  right_inv u := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def spin (a : Circle) : C(Circle,Circle) := ⟨fun z => a*z,by fun_prop⟩

private def unspin (a : Circle) : (spin a).Homotopy (ContinuousMap.id Circle) where
  toFun t := (PathConnectedSpace.somePath a 1 t.1) * t.2
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp [spin]
  map_one_left _ := by simp

def fiber (p : S) : C(Circle,S × Circle) := (ContinuousMap.const Circle p).prodMk (ContinuousMap.id Circle)
private def sectionMap : C(S,S × Circle) := (ContinuousMap.id S).prodMk (.const S 1)

variable (j : C(S × Circle,E)) (p : S)

def sectionHom : Loops S p →* Loops E (j (p,1)) := onLoops (j.comp sectionMap) p
def meridian : Loops E (j (p,1)) := RimIncidence.meridian (j.comp (fiber p)) 1

/-- An arbitrary map of product circle bundles over the surface homeomorphism. -/
def bundleMap (b : S ≃ₜ S) (v : C(S × Circle,Circle)) : C(S × Circle,S × Circle) :=
  ((b : C(S,S)).comp ContinuousMap.fst).prodMk v

def fiberMap (p : S) (v : C(S × Circle,Circle)) : C(Circle,Circle) := v.comp (fiber p)

variable (v : C(S × Circle,Circle)) (K : (fiberMap p v).Homotopy (ContinuousMap.id Circle))

private def baseFiber : Arrow 1 (fiberMap p v 1) :=
  (Path.Homotopic.Quotient.mk (K.evalAt 1)).symm

private theorem map_id_class {X : Type*} [TopologicalSpace X] {x y : X} (v : Arrow x y) :
    v.map (ContinuousMap.id X) = v := by induction v using Path.Homotopic.Quotient.ind with | mk v => rfl

private theorem fiber_based (u : Loops Circle 1) :
    mapBasedLoops (fiberMap p v) (baseFiber p v K) u = u := by
  have h := Based.homotopy K 1 (.refl 1) u
  simp only [Path.Homotopic.Quotient.refl_trans] at h
  apply h.trans
  apply (Based.based_refl (ContinuousMap.id Circle) 1 u).trans
  apply toPathClass_injective
  exact map_id_class (toPathClass u)

variable (b : S ≃ₜ S) (δ : Arrow p (b p))
private def basePath : Arrow (p,(1:Circle)) (bundleMap b v (p,1)) := Path.Homotopic.prod δ (baseFiber p v K)

private theorem horizontal (u : Loops (S × Circle) (p,(1:Circle))) :
    ((product p (1:Circle)) (mapBasedLoops (bundleMap b v) (basePath p v K b δ) u)).1 =
      Based.equivalence b δ ((product p (1:Circle) u).1) := by
  change onLoops (ContinuousMap.fst : C(S × Circle,S)) (p,(1:Circle)) (mapBasedLoops (bundleMap b v) _ u) =
    mapBasedLoops (b : C(S,S)) δ (onLoops ContinuousMap.fst _ u)
  rw [follow]
  refine Eq.trans ?_ (precede (ContinuousMap.fst : C(S × Circle,S)) (b : C(S,S)) δ u).symm
  have h : (basePath p v K b δ).map ContinuousMap.fst = δ := Path.Homotopic.projLeft_prod .. 
  rw [h]; rfl

private theorem vertical (u : Loops Circle 1) :
    mapBasedLoops (bundleMap b v) (basePath p v K b δ) (onLoops (fiber p) 1 u) = onLoops (fiber p) 1 u := by
  apply (product p (1:Circle)).injective
  apply Prod.ext
  · rw [horizontal]
    have h : (product p (1:Circle) (onLoops (fiber p) 1 u)).1 = 1 := by
      change onLoops ContinuousMap.fst _ (onLoops (fiber p) 1 u) = _
      rw [← onLoops_comp]
      let via : C(Circle,Unit) := .const Circle ()
      change onLoops ((ContinuousMap.const Unit p).comp via) 1 u = 1
      rw [onLoops_comp,Subsingleton.elim (onLoops via 1 u) 1]
      exact map_one (onLoops (.const Unit p) ())
    simp [h]
  · change onLoops ContinuousMap.snd _ (mapBasedLoops (bundleMap b v) _ (onLoops (fiber p) 1 u)) =
      onLoops ContinuousMap.snd _ (onLoops (fiber p) 1 u)
    rw [follow,precede,← onLoops_comp]
    have h : (basePath p v K b δ).map ContinuousMap.snd = baseFiber p v K := Path.Homotopic.projRight_prod ..
    rw [h]
    exact (fiber_based p v K u).trans (by
      change u = onLoops (ContinuousMap.id Circle) 1 u
      apply toPathClass_injective
      change toPathClass u = (toPathClass u).map (ContinuousMap.id Circle)
      exact (map_id_class _).symm)

private theorem factor (v : Loops (S × Circle) (p,(1:Circle))) :
    ∃ n : ℤ, onLoops j (p,1) v = sectionHom j p ((product p (1:Circle) v).1) * meridian j p ^ n := by
  let a := (product p (1:Circle) v).1
  let w := (product p (1:Circle) v).2
  refine ⟨((winding 1) w).toAdd,?_⟩
  have person (k : Loops S p) : product p (1:Circle) (onLoops sectionMap p k) = (k,1) := by
    obtain ⟨⟨k⟩⟩ := k
    induction k using Path.Homotopic.Quotient.ind with | mk k => rfl
  have circ (k : Loops Circle 1) : product p (1:Circle) (onLoops (fiber p) 1 k) = (1,k) := by
    obtain ⟨⟨k⟩⟩ := k
    induction k using Path.Homotopic.Quotient.ind with | mk k => rfl
  let l : Loops (S × Circle) (p,1) := onLoops sectionMap p a
  let r : Loops (S × Circle) (p,1) := onLoops (fiber p) 1 w
  have decomp : v = l * r := by
    apply (product p (1:Circle)).injective
    rw [map_mul,show product p (1:Circle) l = _ from person a,show product p (1:Circle) r = _ from circ w]; simp [a,w]
  have power : w = ((winding 1).symm (.ofAdd 1)) ^ ((winding 1) w).toAdd := by
    apply (winding 1).injective
    rw [map_zpow,MulEquiv.apply_symm_apply]
    exact MonoidHom.apply_mint Zc (MonoidHom.id Zc) _
  change onLoops j (p,1) v = sectionHom j p a * meridian j p ^ ((winding 1) w).toAdd
  rw [decomp,map_mul]
  congr 1
  · exact (onLoops_comp ..).symm
  · unfold r
    conv_lhs => rw [power,map_zpow,map_zpow]
    exact congrArg (fun t => t ^ ((winding 1) w).toAdd) (onLoops_comp ..).symm

variable (A : E ≃ₜ E) (H : ((A : C(E,E)).comp j).Homotopy (j.comp (bundleMap b v)))

include H K in
/-- Normalize an actual exterior homeomorphism and its boundary square, with a
chosen surface basing. A character carrying the fiber to +1 rules out twists
of a section with derived image. -/
theorem normalized_bundle (χ : Loops E (j (p,1)) →* Zc) (positive : χ (meridian j p) = .ofAdd 1)
    (derived : (sectionHom j p).range ≤ commutator _) :
    ∃ path : Arrow (j (p,1)) (A (j (p,1))), let Φ := Based.equivalence A path
      Φ (meridian j p) = meridian j p ∧ Φ.toMonoidHom.comp (sectionHom j p) =
        (sectionHom j p).comp (Based.equivalence b δ).toMonoidHom := by
  let η := basePath p v K b δ
  let k := η.map j ▷ (Path.Homotopic.Quotient.mk (H.evalAt (p,1))).symm
  let Φ := Based.equivalence A k
  have sq := Based.square_map j A (p,1) (bundleMap b v) η H
  refine ⟨k,?_,MonoidHom.ext fun x => ?_⟩
  · change Φ (onLoops (j.comp (fiber p)) 1 _) = _
    let w := (winding 1).symm (.ofAdd 1)
    exact (congrArg Φ (onLoops_comp (fiber p) j 1 w)).trans ((sq _).trans ((congrArg (onLoops j (p,1)) (vertical p v K b δ w)).trans (onLoops_comp (fiber p) j 1 w).symm))
  · let u := onLoops sectionMap p x
    let image := mapBasedLoops (bundleMap b v) η u
    have hu : (product p (1:Circle) u).1 = x := by
      change onLoops ContinuousMap.fst _ (onLoops sectionMap p x) = _
      rw [← onLoops_comp]
      apply toPathClass_injective
      change (toPathClass x).map (ContinuousMap.id S) = _
      exact map_id_class _
    have hv : (product p (1:Circle) image).1 = Based.equivalence b δ x := (horizontal ..).trans (congrArg _ hu)
    obtain ⟨n,hn⟩  := factor j p image
    rw [hv] at hn
    have eqn : Φ (sectionHom j p x) = sectionHom j p (Based.equivalence b δ x) * meridian j p ^ n :=
      (show Φ (sectionHom j p x) = onLoops j (p,1) image from (congrArg Φ (onLoops_comp sectionMap j p x)).trans (sq u)).trans hn
    have kills (t : Loops S p) (ψ : Loops E (j (p,1)) →* Zc) : ψ (sectionHom j p t) = 1 :=
      Group.Abelianization.commutator_le_ker ψ (derived ⟨t,rfl⟩)
    have hh := congrArg Multiplicative.toAdd (congrArg χ eqn)
    have hl := kills x (χ.comp Φ.toMonoidHom)
    change χ (Φ (sectionHom j p x)) = 1 at hl
    have hz : n = 0 := by simpa [hl,map_mul,map_zpow,kills,positive] using hh.symm
    rw [hz,zpow_zero,mul_one] at eqn
    exact eqn

/-- Specialization to a continuous gauge rotation. -/
theorem normalized (θ : C(S,Circle)) (J : ((A : C(E,E)).comp j).Homotopy (j.comp (twist b θ : C(_,_))))
    (χ : Loops E (j (p,1)) →* Zc) (positive : χ (meridian j p) = .ofAdd 1)
    (derived : (sectionHom j p).range ≤ commutator _) :
    ∃ path : Arrow (j (p,1)) (A (j (p,1))), let Φ := Based.equivalence A path
      Φ (meridian j p) = meridian j p ∧ Φ.toMonoidHom.comp (sectionHom j p) =
        (sectionHom j p).comp (Based.equivalence b δ).toMonoidHom := by
  let rot : C(S × Circle,Circle) := ⟨fun u => θ u.1 * u.2,by fun_prop⟩
  exact normalized_bundle j p rot (unspin (θ p)) b δ A J χ positive derived


include H in
/-- A peripheral homotopy with arbitrary fiber degree intertwines the
derived-valued push-off exactly. On the meridian the same exterior
automorphism acts by a power, computed with the same basing path. -/
theorem normalized_power (χ : Loops E (j (p,1)) →* Zc)
    (positive : χ (meridian j p)=.ofAdd 1)
    (derived : (sectionHom j p).range ≤ commutator _) :
    ∃ (a : Arrow (j (p,1)) (A (j (p,1)))) (n : ℤ), let Φ := Based.equivalence A a
      Φ (meridian j p) = meridian j p ^ n ∧ Φ.toMonoidHom.comp (sectionHom j p) =
        (sectionHom j p).comp (Based.equivalence b δ).toMonoidHom := by
  let ζ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (1:Circle) (v (p,1)))
  let η : Arrow (p,(1:Circle)) (bundleMap b v (p,1)) := Path.Homotopic.prod δ ζ
  let a := η.map j ▷ (Path.Homotopic.Quotient.mk (H.evalAt (p,1))).symm
  let Φ := Based.equivalence A a
  let M := mapBasedLoops (bundleMap b v) η
  have sq := Based.square_map j A (p,1) (bundleMap b v) η H
  have first (u : Loops (S × Circle) (p,1)) :
      (product p (1:Circle) (M u)).1=Based.equivalence b δ ((product p (1:Circle) u).1) := by
    change onLoops ContinuousMap.fst _ (mapBasedLoops (bundleMap b v) η u) =
      mapBasedLoops (b : C(S,S)) δ (onLoops ContinuousMap.fst _ u)
    rw [follow]
    refine Eq.trans ?_ (precede (ContinuousMap.fst : C(S × Circle,S)) (b : C(S,S)) δ u).symm
    rw [show η.map ContinuousMap.fst = δ from Path.Homotopic.projLeft_prod ..]; rfl
  let w := (winding 1).symm (.ofAdd 1)
  let m := onLoops (fiber p) 1 w
  have fm : (product p (1:Circle) m).1=1 := by
    change onLoops ContinuousMap.fst _ (onLoops (fiber p) 1 w)=1
    rw [←onLoops_comp]
    let via : C(Circle,Unit) := .const _ ()
    change onLoops ((ContinuousMap.const Unit p).comp via) 1 w=1
    rw [onLoops_comp,Subsingleton.elim (onLoops via 1 w) 1]
    exact map_one (onLoops (.const Unit p) ())
  obtain ⟨n,hn⟩ := factor j p (M m)
  rw [first,fm,map_one,map_one,one_mul] at hn
  refine ⟨a,n,?_,MonoidHom.ext fun x => ?_⟩
  · exact (congrArg Φ (onLoops_comp (fiber p) j 1 w)).trans ((sq m).trans hn)
  · let u := onLoops sectionMap p x
    have fu : (product p (1:Circle) u).1=x := by
      change onLoops ContinuousMap.fst _ (onLoops sectionMap p x)=_
      rw [←onLoops_comp]
      exact congrArg toLoop (map_id_class (toPathClass x))
    obtain ⟨t,ht⟩ := factor j p (M u)
    rw [first,fu] at ht
    have eqn : Φ (sectionHom j p x)=sectionHom j p (Based.equivalence b δ x) * meridian j p ^ t :=
      (congrArg Φ (onLoops_comp sectionMap j p x)).trans ((sq u).trans ht)
    have kills (z : Loops S p) (ψ : Loops E (j (p,1)) →* Zc) : ψ (sectionHom j p z)=1 :=
      Group.Abelianization.commutator_le_ker ψ (derived ⟨z,rfl⟩)
    have left : χ (Φ (sectionHom j p x))=1 := kills x (χ.comp Φ.toMonoidHom)
    have val := congrArg Multiplicative.toAdd (congrArg χ eqn)
    have zero : t=0 := by simpa [left,map_mul,map_zpow,kills,positive] using val.symm
    rw [zero,zpow_zero,mul_one] at eqn
    exact eqn

end EmbeddedSurfaces.Boundary
#print axioms EmbeddedSurfaces.Boundary.normalized_power
