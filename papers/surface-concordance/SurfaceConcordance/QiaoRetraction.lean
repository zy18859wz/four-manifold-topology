import SurfaceConcordance.QiaoSum

/-! Projection to X detects the entire image of the obstruction inside
the unsplit quotient. No identification of all of π₁(X × S¹) is needed. -/
noncomputable section
namespace SurfaceConcordance.Qiao
open Raised
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Algebra
variable {G K : Type*} [Group G] [Group K]
    (H : Subgroup G) (J : Subgroup K)
    (ψ : K →* G) (le : ∀ a ∈ J, ψ a ∈ H)
def collapseChains : Chains J →+ SignedTarget.Target H :=
  Finsupp.liftAddHom fun d => zmultiplesHom _
    (SignedTarget.basisClass H (onLabel J H ψ le d,0))

theorem collapse_generator (d : Label J) :
    collapseChains H J ψ le (gen J d) =
      SignedTarget.basisClass H (onLabel J H ψ le d,0) := by
  simp [collapseChains,gen]

theorem collapse_relations : relations J ≤ (collapseChains H J ψ le).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  change collapseChains H J ψ le a = 0
  rcases ha with h | ⟨d,rfl⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    rw [collapse_generator]
    change SignedTarget.basisClass H (label H (ψ 1),0) = 0
    rw [map_one]
    exact SignedTarget.basisClass_unit _
  · rw [map_add,collapse_generator,collapse_generator,onLabel_reverse]
    have eq := SignedTarget.basisClass_reverse H (onLabel J H ψ le d,0)
    simp only [SignedTarget.reverse,neg_zero] at eq
    rw [eq,add_neg_cancel]

def collapse : Target J →+ SignedTarget.Target H :=
  QuotientAddGroup.lift _ _ (collapse_relations H J ψ le)

theorem collapse_basis (d : Label J) :
    collapse H J ψ le (basis J d) =
      SignedTarget.basisClass H (onLabel J H ψ le d,0) := collapse_generator _ _ _ _ _

variable (φ : G →* K) (incl : ∀ a ∈ H, φ a ∈ J) (section_eq : ∀ a, ψ (φ a) = a)

include section_eq in
theorem retract_basis (d : Label H) :
    collapse H J ψ le (transfer H J φ incl (SignedTarget.basisClass H (d,0))) =
      SignedTarget.basisClass H (d,0) := by
  rw [transfer_zero_winding,collapse_basis]
  obtain ⟨a,rfl⟩ := Quotient.exists_rep d
  change SignedTarget.basisClass H (label H (ψ (φ a)),0) = _
  rw [section_eq]

include section_eq in
theorem retract_iota (u : ObstructionVector H) :
    collapse H J ψ le (transfer H J φ incl (SignedTarget.iota H u)) = SignedTarget.iota H u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single d c =>
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
    rw [SignedTarget.iota_single_int]
    have e : Finsupp.single (SignedTarget.coordinateIndex H d) n =
        n • SignedTarget.generator H (SignedTarget.coordinateIndex H d) := by
      simp [SignedTarget.generator]
    rw [e,map_zsmul,map_zsmul,map_zsmul]
    exact congrArg (n • ·) (retract_basis H J ψ le φ incl section_eq d.val)

end Algebra

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] (p : C(E,X)) (v : E)
abbrev spatialHom := FundamentalGroup.map (ContinuousMap.fst : C(X × Raised.Circle,X))
  (productProjection p (v,0))

theorem projectsSubgroup : ∀ a ∈ ambientGroup p v, spatialHom p v a ∈ pointedSubgroup p v := by
  rintro _ ⟨a,rfl⟩
  refine ⟨FundamentalGroup.map (ContinuousMap.fst : C(E × ℝ,E)) (v,0) a,?_⟩
  exact (map_comp ContinuousMap.fst p (v,(0:ℝ)) a).symm.trans
    (map_comp (productProjection p) ContinuousMap.fst (v,0) a)

theorem projection_section (a : FundamentalGroup X (p v)) :
    spatialHom p v (ambientHom p v a) = a := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have e : FundamentalGroup.fromPath ⟦γ⟧ = a := CategoryTheory.End.ext hγ
  subst a
  rfl

def inclusion : ObstructionVector (pointedSubgroup p v) →+ Target (ambientGroup p v) :=
  (push p v).comp (SignedTarget.iota _)

theorem inclusion_injective : Function.Injective (inclusion p v) := by
  intro a b h
  have r := retract_iota _ _ (spatialHom p v) (projectsSubgroup p v)
    (ambientHom p v) (mapsSubgroup p v) (projection_section p v)
  exact SignedTarget.iota_injective _ ((r a).symm.trans
    ((congrArg (collapse _ _ (spatialHom p v) (projectsSubgroup p v)) h).trans (r b)))

end SurfaceConcordance.Qiao
