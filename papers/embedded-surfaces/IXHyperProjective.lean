import IXHyperVolume
import VIIIProjectiveIsometries
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-! Transfer between free, proper actions on half space and discrete subgroups of PSL₂(ℂ).
The topology on PSL₂(ℂ) is the quotient of the subspace topology on complex determinant-one matrices. -/
noncomputable section
open Function Set Topology Filter MeasureTheory
open scoped ENNReal MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

/-- The projective matrix action on geometric upper half-space. -/
structure ProjectiveChart where
  act : PSL(2,ℂ) →* (Upper ≃ₜ Upper)
  faithful : Injective act
  onto : range act = {u | (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧ IsPositive u}
  evaluation : ∀ p : Upper, Continuous fun a => act a p

namespace ProjectiveChart
variable (M : ProjectiveChart)
variable {G : Type} [Group G]

include M in
theorem isometries : GeneralIsometryGroup := ⟨M.act,M.faithful,M.onto⟩

private theorem lift_exists (D : DiscreteAction G) : ∀ g, ∃ a, M.act a=D.rho g := by
  intro g
  have h : D.rho g ∈ range M.act := M.onto ▸ ⟨D.isometry g,D.oriented g⟩
  exact h

/-- Matrix holonomy with the same actual pointwise action. -/
def holonomy (D : DiscreteAction G) : G →* PSL(2,ℂ) where
  toFun := fun g => (M.lift_exists D g).choose
  map_one' := M.faithful (by rw [(M.lift_exists D 1).choose_spec,map_one,map_one])
  map_mul' g h := M.faithful (by rw [(M.lift_exists D (g*h)).choose_spec,map_mul,map_mul,
    (M.lift_exists D g).choose_spec,(M.lift_exists D h).choose_spec])

@[simp] theorem realize (D : DiscreteAction G) (g : G) :
    M.act (M.holonomy D g) = D.rho g := (M.lift_exists D g).choose_spec

theorem holonomy_injective (D : DiscreteAction G) : Injective (M.holonomy D) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  let p : Upper := ⟨fun _=>1,one_pos⟩
  apply D.free g p
  rw [←M.realize D g,h,map_one]
  rfl

/-- Compact-set properness and freeness isolate the identity in the matrix topology. -/
theorem discrete_range (D : DiscreteAction G) : DiscreteTopology (M.holonomy D).range := by
  let p : Upper := ⟨fun _=>1,one_pos⟩
  letI : LocallyCompactSpace Upper := HyperJacobian.open_half.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C,compact,near⟩:=exists_compact_mem_nhds p
  let bad : Set Upper := (fun g : G => D.rho g p) '' ({g : G | ∃ x∈C,D.rho g x∈C} \ {1})
  have finite : bad.Finite := ((D.proper C compact).subset sdiff_subset).image _
  have good : p∉bad := by
    rintro ⟨g,hg,fix⟩
    exact hg.2 (D.free g p fix)
  let E := (M.holonomy D).range
  let eval : E → Upper := fun a=>M.act a.val p
  have he : Continuous eval := (M.evaluation p).comp continuous_subtype_val
  have idp : eval 1=p := by change M.act 1 p=p; rw [map_one]; rfl
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x (rfl : x=1)
  have n : {x | eval x ∈ C ∩ badᶜ} ∈ 𝓝 (1:E) := he.continuousAt.preimage_mem_nhds
    (idp.symm ▸ inter_mem near (finite.isClosed.isOpen_compl.mem_nhds good))
  filter_upwards [n] with a ha
  obtain ⟨g,hg⟩:=a.property
  have e : eval a = D.rho g p := by change M.act a.val p=_; rw [←hg,M.realize]
  by_contra neq
  have ng : g≠1 := by rintro rfl; exact neq (Subtype.ext (hg.symm.trans (map_one _)))
  apply ha.2
  exact ⟨g,⟨⟨p,mem_of_mem_nhds near,e ▸ ha.1⟩,ng⟩,e.symm⟩

abbrev subgroupAction (Γ : Subgroup PSL(2,ℂ)) := M.act.comp Γ.subtype

/-- A finite positive volume fundamental region for the given matrix subgroup acting on H³. -/
def finiteDomain (Γ : Subgroup PSL(2,ℂ)) : Prop :=
  letI := action (M.subgroupAction Γ)
  ∃ s : Set Upper, IsFundamentalDomain Γ s hyperbolicVolume ∧ 0 < hyperbolicVolume s ∧ hyperbolicVolume s ≠ ⊤

/-- An abstractly indexed lattice yields an actual discrete projective subgroup
with a fundamental region of the same positive finite volume. -/
theorem finite_range (A : Lattice G) : M.finiteDomain (M.holonomy A.discrete).range := by
  let D:=A.discrete
  let Γ:=(M.holonomy D).range
  let e : G ≃* Γ := MonoidHom.ofInjective (M.holonomy_injective D)
  letI:=action A.rho
  letI:=action (M.subgroupAction Γ)
  letI:=A.countable
  letI : MeasurableConstSMul G Upper := ⟨fun g=>(A.rho g).continuous.measurable⟩
  letI : SMulInvariantMeasure G Upper hyperbolicVolume :=
    ⟨fun g _ h=>(A.preserves g).measure_preimage h.nullMeasurableSet⟩
  obtain ⟨s,hs⟩:=A.hasDomain.ExistsIsFundamentalDomain
  have reindex : IsFundamentalDomain Γ s hyperbolicVolume := by
    have h:=hs.preimage_of_equiv (f:=id) (MeasurePreserving.id hyperbolicVolume).quasiMeasurePreserving e.bijective (fun g p=>by
      change M.act (M.holonomy D g) p = A.rho g p
      rw [M.realize]; rfl)
    exact h
  have v : coVolume A.rho=hyperbolicVolume s := hs.covolume_eq_volume _
  exact ⟨s,reindex,v ▸ A.positive,v ▸ A.finite⟩

/-- Discrete faithful rigidity for actual matrix subgroups. The target need not have finite covolume. -/
def subgroupRigidity : Prop :=
  ∀ (Γ Δ : Subgroup PSL(2,ℂ)), DiscreteTopology Γ → DiscreteTopology Δ → M.finiteDomain Γ →
    ∀ e : Γ ≃* Δ, ∃ u : Upper ≃ₜ Upper,
      (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧
      ∀ g : Γ,∀ p,u (M.act g.val p)=M.act (e g).val (u p)

/-- The usual rank-two free subgroup theorem for a finite-covolume discrete matrix subgroup. -/
def subgroupFree : Prop :=
  ∀ Γ : Subgroup PSL(2,ℂ), DiscreteTopology Γ → M.finiteDomain Γ →
    ∃ f : FreeGroup Bool →* Γ,Injective f

theorem rigidity (h : M.subgroupRigidity) : DiscreteRigidity := by
  apply IsometricRigidity.discrete
  intro G H _ _ A B e
  let a:=MonoidHom.ofInjective (M.holonomy_injective A.discrete)
  let b:=MonoidHom.ofInjective (M.holonomy_injective B)
  let f:=a.symm.trans (e.trans b)
  obtain ⟨u,metric,conj⟩:=h _ _ (M.discrete_range A.discrete) (M.discrete_range B) (M.finite_range A) f
  refine ⟨u,metric,fun g p=>?_⟩
  have term:=conj (a g) p
  have compat : f (a g)=b (e g) := by simp [f]
  rw [compat] at term
  change u (M.act (M.holonomy A.discrete g) p)=M.act (M.holonomy B (e g)) (u p) at term
  simpa only [M.realize,Lattice.discrete] using term

theorem free (h : M.subgroupFree) : FreeSubgroup := by
  intro G _ A
  obtain ⟨f,inj⟩:=h _ (M.discrete_range A.discrete) (M.finite_range A)
  let e:=MonoidHom.ofInjective (M.holonomy_injective A.discrete)
  exact ⟨e.symm.toMonoidHom.comp f,e.symm.injective.comp inj⟩
end ProjectiveChart
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.ProjectiveChart.discrete_range
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.ProjectiveChart.finite_range
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.ProjectiveChart.rigidity
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.ProjectiveChart.free
