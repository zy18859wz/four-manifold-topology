module

public import Brunnian.Geometry.Surgery

/-! # Relabelling a simultaneous surgery diagram -/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem drill_equiv {α β : Type} (e : α ≃ β) (H X : Region) (u : β → V → V) :
    drill H X (u ∘ e) = drill H X u := by
  ext x
  rw [mem_drill,mem_drill]
  exact and_congr_right fun _ => ⟨fun h i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j,fun h j => h (e j)⟩

theorem CircleSurgery.relabel {α β : Type} {X Y : Region} {u v : β → V → V} {f : V → V}
    (s : CircleSurgery X Y u v f) (e : α ≃ β) :
    CircleSurgery X Y (u ∘ e) (v ∘ e) f := by
  refine ⟨s.old.reindex e.injective,s.new.reindex e.injective,?_,fun i => s.seamEq (e i)⟩
  rw [drill_equiv,drill_equiv]
  exact s.outside

end Brunnian
