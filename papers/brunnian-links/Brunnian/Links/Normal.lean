module

public import Brunnian.Surgery.Fill
public import Brunnian.Units.Meridian

/-! # Normal generation without an assumption on the knot group -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Subgroup

variable {ι : Type} {G : Type} [Group G]

theorem normal_lift [Unique ι] (e : G ≃* Zed) (x : ι → G)
    (h : normalClosure (range x) = ⊤) :
    Bijective (FreeGroup.lift x) := by
  let b := FreeGroup.lift x
  have z (g y : G) : g * y * g⁻¹ = y := by
    apply e.injective
    rw [map_mul,map_mul,map_inv,mul_comm (e g),mul_inv_cancel_right]
  let _ : b.range.Normal := ⟨fun y hy g => by rw [z]; exact hy⟩
  have s : Surjective b := by
    have a : normalClosure (range x) ≤ b.range := by
      apply normalClosure_le_normal
      rintro _ ⟨j,rfl⟩
      exact ⟨FreeGroup.of j,FreeGroup.lift_apply_of⟩
    rw [h] at a
    exact fun y => a (show y ∈ (⊤ : Subgroup G) from trivial)
  exact ⟨cyclic_injective_of_character FreeGroup.mulEquivIntOfUnique.symm s e.toMonoidHom
    (a := e.symm zGen) (by change e (e.symm zGen) ≠ 1; rw [e.apply_symm_apply]; exact zGen_ne),s⟩

namespace LinkData
variable (D : LinkData ι)

theorem meridians_exist (h₂ : SimplyConnectedSpace ↥(sphere 2)) :
    ∃ x : ι → D.X.π, ∀ i, Meridian D.X (D.u i) (x i) := by
  obtain ⟨A,hA⟩ := model_seam
  obtain ⟨e⟩ := seam_group h₂ A (by rw [hA])
  let q (i : ι) := Emb.ofMap A D.X (f := D.u i) (by rw [hA]; exact D.peripheral i)
  exact ⟨fun i => (q i).π (e zGen),fun i => ⟨A,q i,e,hA,fun _ _ => rfl,rfl⟩⟩

variable [Finite ι]

/-- All independent choices of basings and signs normally generate. -/
theorem normal_generation (p : ExcisionInputs) (t : CapFacts)
    (h₄ : SimplyConnectedSpace ↥(sphere 4))
    {x : ι → D.X.π} (hx : ∀ i, Meridian D.X (D.u i) (x i)) :
    normalClosure (range x) = ⊤ := by
  obtain ⟨S,hS,_,sc⟩ := standard_sphere h₄
  let j := Emb.incl D.X S (by rw [hS]; exact D.exterior_sub)
  have u : Tubes cap S.pts D.u := by rw [hS]; exact D.tubes
  have d : IsDiff j.f D.X.pts (drill cap S.pts D.u) := by
    change IsDiff id _ _
    rw [hS,D.Xpts]
    exact .id _
  have r := cap_relations t p u j d x hx (fun _ _ _ => rfl)
  rw [← r.kernel]
  exact top_unique (fun y _ => MonoidHom.mem_ker.mpr (sc.elim _ _))

end LinkData
end Brunnian
