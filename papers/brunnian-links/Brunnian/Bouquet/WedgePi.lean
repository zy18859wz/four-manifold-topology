module

public import Brunnian.Bouquet.WedgePiHomotopy
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Generating the group of the unlink bouquet

Projection contracts each higher-sphere summand loop, and the winding
number supplies one generator for all loops on each coordinate circle.
The resulting free group epimorphism is available at every basepoint
and on any space homotopy equivalent to this bouquet.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function CategoryTheory FundamentalGroup ContinuousMap

namespace WedgePi

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem lift_loop (f : C(X,Y)) (r : C(Y,X)) {x : X} (v : r (f x) = x)
    (p : Path (f x) (f x)) (a : ∀ t, f (r (p t)) = p t) :
    cls p ∈ (map f x).range := by
  let q : Path x x := ⟨(p.map r.continuous).toContinuousMap,
    (p.map r.continuous).source.trans v,(p.map r.continuous).target.trans v⟩
  have e : q.map f.continuous = p := Path.ext (funext a)
  exact ⟨cls q,congrArg cls e⟩

theorem simple_loop [SimplyConnectedSpace X] (f : C(X,Y)) (r : C(Y,X))
    {x : X} {y : Y} (u : f x = y) (v : r y = x) (p : Path y y)
    (a : ∀ t, f (r (p t)) = p t) : cls p = 1 := by
  subst y
  obtain ⟨q,hq⟩ := lift_loop f r v p a
  rw [← hq,Subsingleton.elim q 1,map_one]

theorem cyclic (x : Circle) :
    ∃ g : FundamentalGroup Circle x, ∀ h, ∃ k : ℤ, g ^ k = h := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let e := AddCircle.homeomorphCircle'
  obtain ⟨y,rfl⟩ := e.surjective x
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  let j : FundamentalGroup (AddCircle (2 * Real.pi)) y ≃* FundamentalGroup Circle (e y) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y)
  let k := (AddCircle.windingNumberIso y).symm.trans j
  refine ⟨k (Multiplicative.ofAdd 1),fun h => ⟨(k.symm h).toAdd,?_⟩⟩
  rw [← map_zpow]
  simp [← ofAdd_zsmul]

theorem circle_loops (f : C(Circle,Y)) (r : C(Y,Circle)) {y : Y}
    (u : f 1 = y) (v : r y = 1) :
    ∃ g : FundamentalGroup Y y, ∀ p : Path y y,
      (∀ t, f (r (p t)) = p t) → ∃ k : ℤ, g ^ k = cls p := by
  subst y
  obtain ⟨g,h⟩ := cyclic 1
  refine ⟨map f 1 g,fun p a => ?_⟩
  obtain ⟨q,hq⟩ := lift_loop f r v p a
  obtain ⟨k,hk⟩ := h q
  exact ⟨k,by rw [← map_zpow,hk,hq]⟩

variable {n m : ℕ}

theorem based_generators (hn : 1 ≤ n) (m : ℕ) :
    ∃ q : FreeGroup (Fin m) →* FundamentalGroup (Space n m) (base n m), Surjective q := by
  let _ := higher_simple hn
  have c (i : Fin m) : circleIn i 1 = base n m :=
    circle_hit (i := i) (z := base n m) (Or.inl rfl)
  choose g h using fun i => circle_loops (circleIn i) (cp i) (c i) rfl
  refine ⟨FreeGroup.lift g,summands hn (FreeGroup.lift g).range ?_⟩
  rintro (i|i) p hp
  · have a : sphereIn i (pole (n+1)) = base n m :=
      sphere_hit (i := i) (z := base n m) (Or.inl rfl)
    rw [simple_loop (sphereIn i) (sp i) a rfl p (fun t => sphere_hit (hp (mem_range_self t)))]
    exact Subgroup.one_mem _
  · obtain ⟨k,e⟩ := h i p (fun t => circle_hit (hp (mem_range_self t)))
    exact ⟨FreeGroup.of i ^ k,by rw [map_zpow,FreeGroup.lift_apply_of,e]⟩

end WedgePi

variable {n m : ℕ}

theorem wedge_generators (hn : 1 ≤ n) (z : Wedge (clusterBase n m) (Fin m)) :
    ∃ q : FreeGroup (Fin m) →* FundamentalGroup _ z, Surjective q := by
  let _ := (WedgePi.axes hn m).connected
  let k := fundamentalGroupMulEquivOfPathConnected (WedgePi.base n m) z
  obtain ⟨q,hq⟩ := WedgePi.based_generators hn m
  exact ⟨k.toMonoidHom.comp q,k.surjective.comp hq⟩

theorem generators_of_wedge (hn : 1 ≤ n) {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₕ Wedge (clusterBase n m) (Fin m)) (y : Y) :
    ∃ q : FreeGroup (Fin m) →* FundamentalGroup Y y, Surjective q := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let k : FundamentalGroup Y y ≃* FundamentalGroup _ (e y) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y)
  obtain ⟨q,hq⟩ := wedge_generators hn (e y)
  exact ⟨k.symm.toMonoidHom.comp q,k.symm.surjective.comp hq⟩

theorem joined_of_wedge (hn : 1 ≤ n) {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₕ Wedge (clusterBase n m) (Fin m)) (x y : Y) : Joined x y := by
  let _ := (WedgePi.axes hn m).connected
  obtain ⟨F⟩ := e.left_inv
  have a (z : Y) : Joined (e.invFun (e z)) z :=
    ⟨⟨⟨fun t => F (t,z),F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      F.apply_zero z,F.apply_one z⟩⟩
  have k : Joined (e x) (e y) := ⟨PathConnectedSpace.somePath _ _⟩
  exact (a x).symm.trans ((k.map e.invFun.continuous).trans (a y))

end Brunnian.Bouquet
