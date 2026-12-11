import SurfaceConcordance.GeometricMinimum
import SurfaceConcordance.JetInputs

/-! The height-only obstruction on a specified crossed circle of a fixed
track. No group, labeling, or finiteness assumption occurs here. -/
noncomputable section
namespace SurfaceConcordance.CircleCount
open Topology

/-- A point of this very component persists as a double point upon
adjoining any continuous real coordinate to the map. -/
theorem AllCrossed.height_collision {M Q : Type*} [TopologicalSpace M] {A : M → Q}
    (c : AllCrossed A) (h : C(M,ℝ)) :
    ∃ q ∈ orderedOver c.val, (A q.val.1,h q.val.1) = (A q.val.2,h q.val.2) := by
  obtain ⟨p,hp⟩ := c.property.2.nonempty
  obtain ⟨q,hq,e⟩ := height_collision_of_swap_mem h h.continuous
    c.property.2.isPreconnected hp (swap_mem_orderedOver hp)
  exact ⟨q,hq,Prod.ext q.property.2 e⟩

/-- Introduction, height-only obstruction. Use the original homotopy
with its original time parameter. The two points witnessing failure of
injectivity project to the given crossed circle. -/
theorem AllCrossed.height_slice {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {f g : C(S,X)} (F : f.Homotopy g)
    (c : AllCrossed (Jet.graph (fun z : S × I => F (z.2,z.1)))) (h : C(S × I,ℝ)) :
    ∃ (t : I) (x y : S), x ≠ y ∧
      (F (t,x),h (x,t)) = (F (t,y),h (y,t)) ∧
      (∃ q ∈ orderedOver c.val, q.val = ((x,t),(y,t))) ∧
      ¬ Function.Injective (fun z => (F (t,z),h (z,t))) := by
  obtain ⟨⟨⟨⟨x,t⟩,⟨y,u⟩⟩,ne,eq⟩,hq,e⟩ := c.height_collision h
  change (F (t,x),t) = (F (u,y),u) at eq
  have et : t = u := congrArg Prod.snd eq
  subst u
  have n : x ≠ y := fun a => ne (Prod.ext a rfl)
  have ex := congrArg Prod.fst eq
  have eh := congrArg Prod.snd e
  have a : (F (t,x),h (x,t)) = (F (t,y),h (y,t)) :=
    Prod.ext ex eh
  exact ⟨t,x,y,n,a,⟨_,hq,rfl⟩,fun inj => n (inj a)⟩

end SurfaceConcordance.CircleCount
