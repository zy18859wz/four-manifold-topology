import VIIIHyperbolicGeometryCore
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-! Linear holonomy and two independent hyperbolic transformations give
the group facts needed at *every* basepoint of the exterior. -/
noncomputable section
open Function Set Matrix Equiv OAI.AlgebraicTopology.VanKampen
open scoped MatrixGroups Pointwise
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def entries (A : Mat) : Fin 3 → ℂ := ![A 0 0-A 1 1,A 0 1,A 1 0]

private theorem ext_two {A B : Mat} (h00 : A 0 0=B 0 0) (h01 : A 0 1=B 0 1)
    (h10 : A 1 0=B 1 0) (h11 : A 1 1=B 1 1) : A=B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Commutation of two-by-two matrices is proportionality of their
off-diagonal entries and the difference of their diagonal entries. -/
private theorem matrix_commute (A B : Mat) :
    Commute A B ↔ ∀ i j,entries A i * entries B j=entries A j * entries B i := by
  constructor
  · intro h i j
    have h₁ := congrArg (fun m:Mat=>m 0 0) h.eq
    have h₂ := congrArg (fun m:Mat=>m 0 1) h.eq
    have h₃ := congrArg (fun m:Mat=>m 1 0) h.eq
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [entries]
    all_goals first | linear_combination h₁ | linear_combination -h₁ | linear_combination h₂ | linear_combination -h₂ | linear_combination h₃ | linear_combination -h₃
  · intro h
    have h₁:=h 1 2
    have h₂:=h 0 1
    have h₃:=h 0 2
    simp [entries] at h₁ h₂ h₃
    apply ext_two <;> simp only [Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination -h₃
    · linear_combination -h₁

theorem sl_centralizers {G : Type} [Group G] [IsMulTorsionFree G]
    (ρ : G →* SL(2,ℂ)) (faith : Injective ρ) (x : G) (nx : x ≠ 1) (y z : G)
    (hy : Commute y x) (hz : Commute z x) : Commute y z := by
  let A := (ρ x).val
  have nonscalar : ∃ j,entries A j≠0 := by
    by_contra! zero
    have ha := zero 0
    have hb := zero 1
    have hc := zero 2
    simp [entries] at ha hb hc
    have hd : A 0 0*A 1 1=1 := by
      have d : A.det=1 := (ρ x).property
      rwa [Matrix.det_fin_two,hb,zero_mul,sub_zero] at d
    apply nx
    apply sq_eq_one.mp
    apply faith
    rw [map_pow,map_one,pow_two]
    apply Subtype.ext
    change A*A=1
    have diag := sub_eq_zero.mp ha
    rw [diag] at hd
    apply ext_two <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hb,hc,diag,hd]
  obtain ⟨j,nj⟩:=nonscalar
  let φ : SL(2,ℂ) →* Mat := Matrix.SpecialLinearGroup.coeMonoidHom
  have Y:=(matrix_commute A (ρ y).val).mp ((hy.symm.map ρ).map φ)
  have Z:=(matrix_commute A (ρ z).val).mp ((hz.symm.map ρ).map φ)
  apply (commute_map_iff ((Subtype.val_injective : Injective φ).comp faith) (f:=φ.comp ρ)).mp
  apply (matrix_commute _ _).mpr
  intro i k
  apply mul_left_cancel₀ (mul_ne_zero nj nj)
  change (entries A j*entries A j)*(entries (ρ y).val i*entries (ρ z).val k)=
    (entries A j*entries A j)*(entries (ρ y).val k*entries (ρ z).val i)
  calc
    _=(entries A j*entries (ρ y).val i)*(entries A j*entries (ρ z).val k) := by ring
    _=(entries A i*entries (ρ y).val j)*(entries A k*entries (ρ z).val j) := by rw [Y j i,Z j k]
    _=(entries A k*entries (ρ y).val j)*(entries A i*entries (ρ z).val j) := by ring
    _=(entries A j*entries (ρ y).val k)*(entries A j*entries (ρ z).val i) := by rw [Y j k,Z j i]
    _=_ := by ring

/-- The rank-two free group maps onto the nonsolvable symmetric group
on five letters by a full cycle and an adjacent transposition. -/
theorem free_nonsolvable : ¬Group.IsSolvable (FreeGroup Bool) := by
  let σ := finRotate 5
  let τ := Equiv.swap (0:Fin 5) (σ 0)
  let gens : Bool → Equiv.Perm (Fin 5) := fun b=>if b then σ else τ
  let q:=FreeGroup.lift gens
  have surj : Surjective q := by
    apply MonoidHom.range_eq_top.mp
    rw [←top_le_iff,←Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate (n:=3)) (support_finRotate (n:=3)) (0:Fin 5),Subgroup.closure_le]
    rintro _ (rfl|rfl)
    · exact ⟨FreeGroup.of true,by simp [q,gens,σ]⟩
    · exact ⟨FreeGroup.of false,by simp [q,gens,τ,σ]⟩
  intro h
  letI:=h
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective (f:=q) surj)

/-- A lifted faithful complex two-dimensional linear representation. -/
def LinearHolonomy : Prop :=
  ∀ (G : Type) [Group G], Lattice G → ∃ ρ : G →* SL(2,ℂ), Injective ρ

/-- Two independent loxodromics, after taking powers, exchange exterior
and interior of four disjoint regions of actual upper half space. -/
def SchottkyDomains : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G),
    ∃ (a : Bool→G) (X Y : Bool→Set Upper), (∀ i,(X i).Nonempty) ∧
      Pairwise (fun i j=>Disjoint (X i) (X j)) ∧ Pairwise (fun i j=>Disjoint (Y i) (Y j)) ∧
      (∀ i j,Disjoint (X i) (Y j)) ∧
      (∀ i,∀p∉Y i,A.rho (a i) p ∈ X i) ∧ (∀ i,∀p∉X i,A.rho ((a i)⁻¹) p ∈ Y i)

theorem nonsolvable {G : Type} [Group G] (A : Lattice G) (sch : SchottkyDomains) :
    ¬Group.IsSolvable G := by
  obtain ⟨a,X,Y,ne,dx,dy,dxy,hx,hy⟩:=sch G A
  letI:=action A.rho
  have inj:=FreeGroup.injective_lift_of_ping_pong a X Y ne dx dy dxy
    (fun i=>by rintro _ ⟨p,hp,rfl⟩; exact hx i p hp)
    (fun i=>by rintro _ ⟨p,hp,rfl⟩; exact hy i p hp)
  intro h
  letI:=h
  exact free_nonsolvable (Group.isSolvable_of_isSolvable_injective (f:=FreeGroup.lift a) inj)

theorem group_facts (linear : LinearHolonomy) (domains : SchottkyDomains)
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (J : Covered o₁ o₃) (h : Hyperbolic J.knot) : HyperbolicGroupFacts J.group := by
  let M:=h.some
  let A:=M.lattice
  let e:=M.based J.base
  letI:=A.torsionFree
  letI:=e.injective.isMulTorsionFree e.toMonoidHom
  obtain ⟨ρ,inj⟩:=linear _ A
  refine ⟨inferInstance,sl_centralizers (ρ.comp e.toMonoidHom) (inj.comp e.injective),?_⟩
  intro s
  letI:=s
  exact nonsolvable A domains (Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective)

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.sl_centralizers
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.free_nonsolvable
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.nonsolvable
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.group_facts
