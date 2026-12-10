import IXOrdinarySurface
import IXSiteBanks

/-! Labelling two boundary circles in the uniform classification and single
boundary extension laws. -/
noncomputable section
open Function Set Topology
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
variable {X : Type} [TopologicalSpace X] {p : Bool → C(Circle,X)}

def parametrized (S : Surface p) : Bool×Circle ≃ₜ edge p := by
  let :=S.hausdorff
  let w : Bool×Circle→X := fun x=>p x.1 x.2
  have cw : Continuous w := continuous_prod_of_discrete_left.mpr (fun b=>(p b).continuous)
  let f : Bool×Circle→edge p := fun x=>⟨w x,by rcases x with ⟨b,z⟩; cases b; exact Or.inl (mem_range_self z); exact Or.inr (mem_range_self z)⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ?_) (cw.subtype_mk _)
  constructor
  · rintro ⟨b,z⟩ ⟨c,w⟩ eqn
    have h : p b z=p c w := congrArg Subtype.val eqn
    cases b <;> cases c
    · exact Prod.ext rfl ((S.embedded _).injective h)
    · exact (disjoint_left.mp S.disjoint (mem_range_self z) (h.symm ▸ mem_range_self w)).elim
    · exact (disjoint_left.mp S.disjoint (mem_range_self w) (h ▸ mem_range_self z)).elim
    · exact Prod.ext rfl ((S.embedded _).injective h)
  · rintro ⟨_,⟨z,rfl⟩|⟨z,rfl⟩⟩
    · exact ⟨(false,z),rfl⟩
    · exact ⟨(true,z),rfl⟩

theorem parametrized_apply (S : Surface p) (b : Bool) (z : Circle) :
    (parametrized S (b,z)).val=p b z := rfl

private def coordinates (S : Surface p) : Fin 2×Circle ≃ₜ edge p :=
  (((Homeomorph.ofDiscrete finTwoEquiv).prodCongr (Homeomorph.refl Circle))).trans (parametrized S)
private theorem component (S : Surface p) (b : Bool) :
    circles (coordinates S) (finTwoEquiv.symm b)=p b := by
  apply ContinuousMap.ext; intro z
  change p (finTwoEquiv (finTwoEquiv.symm b)) z=p b z
  rw [Equiv.apply_symm_apply]

theorem classify_two (h : NormalForms) : Classification := by
  obtain ⟨M,all,rank⟩:=h
  let T : TwoBoundaryModels:=⟨M.space 2,fun r b=>M.circles 2 r (finTwoEquiv.symm b)⟩
  refine ⟨T,?_,?_⟩
  · intro Y _ p S
    obtain ⟨r,e,he⟩:=all Y (edge p) S.ordinary 2 (by decide) (coordinates S)
    exact ⟨r,e,fun b=>by simpa only [component] using he (finTwoEquiv.symm b)⟩
  · intro r x
    have hr:=rank 2 (by decide) r x
    exact (show 2*r+2-1=2*r+1 by omega) ▸ hr

theorem extend_two (h : BoundaryTheorem) : OneBoundaryExtension := by
  intro Y _ p S u
  obtain ⟨e,along,edgeMap⟩:=h Y (edge p) S.ordinary 2 (coordinates S) (finTwoEquiv.symm false) u
  exact ⟨e,fun z=>by simpa only [component] using along z, by simpa only [component] using edgeMap (finTwoEquiv.symm true)⟩
end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.classify_two
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.extend_two
