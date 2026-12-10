import EmbeddedSurfaces.Topology.GluingCoordinates

/-! Change the access path to an amalgam edge by a loop in the old vertex.
The old vertex map is fixed, while the new vertex changes by that loop. -/
noncomputable section
namespace EmbeddedSurfaces.Amalgam
universe u
variable {A B : Type u} {E : Type*} [Group A] [Group B] [Group E] (l : E →* A) (j : E →* B) (c : A)
def whiskeredEdge : E →* A := (MulAut.conj c⁻¹).toMonoidHom.comp l
local notation "m" => whiskeredEdge l c

def changeWhisker : GroupPushout l j ≃* GroupPushout m j :=
  (diagramEquiv l j m j (MulAut.conj c⁻¹) (MulEquiv.refl _) (MulEquiv.refl _) (fun _ => rfl) (fun _ => rfl)).trans
    (MulAut.conj (left m j c))

theorem whisker_left (x : A) : changeWhisker l j c (left l j x)=left m j x := by
  change left m j c * congrMap l j m j (MulAut.conj c⁻¹) (MulEquiv.refl _) (MulEquiv.refl _) (fun _ => rfl) (fun _ => rfl) (left l j x) * (left m j c)⁻¹=_
  unfold congrMap
  rw [lift_left]
  change left m j c * left m j (c⁻¹ * x * (c⁻¹)⁻¹) * (left m j c)⁻¹=_
  simp only [map_mul,map_inv,inv_inv]
  group

theorem whisker_right (x : B) : changeWhisker l j c (right l j x)=MulAut.conj (left m j c) (right m j x) := by
  change left m j c * congrMap l j m j (MulAut.conj c⁻¹) (MulEquiv.refl _) (MulEquiv.refl _) (fun _ => rfl) (fun _ => rfl) (right l j x) * (left m j c)⁻¹=_
  unfold congrMap
  rw [lift_right]; rfl

end EmbeddedSurfaces.Amalgam
#print axioms EmbeddedSurfaces.Amalgam.changeWhisker
#print axioms EmbeddedSurfaces.Amalgam.whisker_left
#print axioms EmbeddedSurfaces.Amalgam.whisker_right
