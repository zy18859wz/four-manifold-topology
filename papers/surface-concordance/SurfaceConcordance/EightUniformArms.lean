import SurfaceConcordance.EightUniformAgreement

/-! Collapse a half-open collar to its lip. This lets us compute the
actual character on the open pieces used in the free product. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {ι : Type} [Finite ι] {A U Z : Type} [TopologicalSpace A] [TopologicalSpace U]
    [TopologicalSpace Z] {a : ι → Rim → A}

theorem retract_arms (Q : Joined a (B:=fun _ => Arm) (fun _ => lip) U) (ca : ∀ i,Continuous (a i)) :
    ∃ r : C(U,A), ∀ (f : C(U,Z)), f.Homotopic ((f.comp ⟨Q.base,Q.left.continuous⟩).comp r) := by
  obtain ⟨r,rb,rr⟩ := Q.lift (ContinuousMap.id A)
    (fun i => ⟨a i ∘ Prod.fst,(ca i).comp continuous_fst⟩) (fun _ _ => rfl)
  let d : Arm × I → Arm := fun z =>
    (z.1.1,⟨(1-z.2.val)*z.1.2.val,mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.2.property⟩)
  have cd : Continuous d := by unfold d; fun_prop
  let b := (⟨fun z : A × I => Q.base z.1,Q.left.continuous.comp continuous_fst⟩ : C(A × I,U)).curry
  let h := fun i => (⟨(Q.limb i) ∘ d,(Q.right i).continuous.comp cd⟩ : C(Arm × I,U)).curry
  have seam (i z) : b (a i z) = h i (lip z) := by
    apply ContinuousMap.ext
    intro t
    have eq : d (lip z,t) = lip z := Prod.ext rfl (Subtype.ext (mul_zero _))
    exact (Q.meet i z).trans (congrArg (Q.limb i) eq.symm)
  obtain ⟨L,old,side⟩ := Q.lift b h seam
  let V := L.uncurry.comp ContinuousMap.prodSwap
  have ini (u) : V (0,u) = u := by
    rcases Q.covers u with ⟨x,rfl⟩ | ⟨i,y,rfl⟩
    · exact congrArg (fun k : C(I,U) => k 0) (old x)
    · have e : d (y,0) = y := by ext <;> simp [d]
      exact (congrArg (fun k : C(I,U) => k 0) (side i y)).trans (congrArg (Q.limb i) e)
  have endpt (u) : V (1,u) = Q.base (r u) := by
    rcases Q.covers u with ⟨x,rfl⟩ | ⟨i,y,rfl⟩
    · rw [rb]
      exact congrArg (fun k : C(I,U) => k 1) (old x)
    · rw [rr]
      have e : d (y,1) = lip y.1 := Prod.ext rfl (Subtype.ext (by
        change (1-(1:ℝ))*y.2.val = 0
        simp))
      exact (congrArg (fun k : C(I,U) => k 1) (side i y)).trans
        ((congrArg (Q.limb i) e).trans (Q.meet i y.1).symm)
  exact ⟨r,fun f => ⟨⟨f.comp V,fun u => congrArg f (ini u),fun u => congrArg f (endpt u)⟩⟩⟩

theorem homotopic_arms (Q : Joined a (B:=fun _ => Arm) (fun _ => lip) U) (ca : ∀ i,Continuous (a i))
    (f g : C(U,Z)) (agree : ∀ x,f (Q.base x) = g (Q.base x)) : f.Homotopic g := by
  obtain ⟨r,h⟩ := retract_arms (Z:=Z) Q ca
  have eq : f.comp ⟨Q.base,Q.left.continuous⟩ = g.comp ⟨Q.base,Q.left.continuous⟩ :=
    ContinuousMap.ext agree
  exact (h f).trans (by rw [eq]; exact (h g).symm)

theorem disk_null_arms (Q : Joined a (B:=fun _ => Arm) (fun _ => lip) U) (ca : ∀ i,Continuous (a i))
    (f : C(U,Z)) (e : C(Disk,Z)) (d : C(A,Disk))
    (agree : ∀ x,f (Q.base x) = e (d x)) : f.Homotopic (ContinuousMap.const _ (e center)) := by
  obtain ⟨r,h⟩ := retract_arms (Z:=Z) Q ca
  let k : I × U → Disk := fun z =>
    ⟨AffineMap.lineMap (d (r z.2)).val center.val z.1.val,
      (convex_closedBall _ _).lineMap_mem (d (r z.2)).property center.property z.1.property⟩
  have ck : Continuous k := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    fun_prop
  apply (h f).trans
  refine ⟨⟨e.comp ⟨k,ck⟩,?_,?_⟩⟩
  · intro u
    exact (congrArg e (show k (0,u) = d (r u) from
      Subtype.ext (AffineMap.lineMap_apply_zero _ _))).trans (agree _).symm
  · intro u
    exact congrArg e (show k (1,u) = center from Subtype.ext (AffineMap.lineMap_apply_one _ _))

end SurfaceConcordance.Sum.Glue.Six.History
