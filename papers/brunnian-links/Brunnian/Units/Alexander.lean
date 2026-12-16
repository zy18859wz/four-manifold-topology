module

public import Brunnian.Units.Tubed
public import Brunnian.Units.VanKampen
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Alexander duality and the meridian subgroup

The external homology statement is classical Alexander duality for an
embedded sphere with its normal disk bundle, in the degree-one Hurewicz
identification. The meridian circle generates the integral first homology
of the exterior. Below we derive injectivity on the fundamental group,
the boundary criterion, and the free-group converse from this statement.
-/

@[expose] public section

noncomputable section

namespace Brunnian.KnotUnits

open Function Set

/-- The product fundamental group of S¹ × S² and Alexander duality in the
meridian coordinates. The second field only asserts bijectivity *after*
postcomposition with abelianization. -/
structure MeridianDuality : Prop where
  product : ∀ (R : Region), Diffeomorphic R seam →
    ∃ D : Body 3, D.pts = R ∧ Nonempty (Zed ≃* D.π)
  duality : ∀ {M : Four} (K : Tubed M), M.pts = sphere 4 →
    ∀ {D : Body 3}, D.pts = bd4 K.ext.pts →
      ∀ i : Emb D K.ext, i.f = id → Bijective (Group.Abelianization.of.comp i.π)

/-- A free group with infinite cyclic abelianization has rank one, including
when no finiteness assumption was imposed on the original free basis. -/
theorem cyclic_of_free_abelianization {G : Type} [Group G] (hf : IsFreeGroup G)
    (e : Zed ≃* Group.Abelianization G) : Nonempty (Zed ≃* G) := by
  let b := IsFreeGroup.toFreeGroup G
  let u : FreeAbelianGroup Unit ≃+ FreeAbelianGroup (IsFreeGroup.Generators G) :=
    (FreeAbelianGroup.uniqueEquiv Unit).trans
      (MulEquiv.toAdditive (e.trans b.abelianizationCongr))
  let σ := Equiv.ofFreeAbelianGroupEquiv u
  let z : FreeGroup Unit ≃* Zed := FreeGroup.mulEquivIntOfUnique
  exact ⟨z.symm.trans ((FreeGroup.freeGroupCongr σ).trans b.symm)⟩

namespace Tubed

variable {M : Four} (K : Tubed M) (ad : MeridianDuality) (hM : M.pts = sphere 4)

include ad hM

theorem boundary_injective {D : Body 3} (hD : D.pts = bd4 K.ext.pts)
    (i : Emb D K.ext) (hi : i.f = id) : Injective i.π := by
  intro x y h
  exact (ad.duality K hM hD i hi).1 (congrArg Group.Abelianization.of h)

/-- The actual boundary inclusion and a choice of isomorphism with the
infinite cyclic group. -/
theorem boundary_data :
    ∃ (D : Body 3) (i : Emb D K.ext) (_ : Zed ≃* D.π),
      D.pts = bd4 K.ext.pts ∧ i.f = id ∧ Bijective (Group.Abelianization.of.comp i.π) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := ad.product _ K.boundary_model
  let i := Emb.incl D K.ext (hD ▸ edge_subset)
  exact ⟨D, i, e, hD, rfl, ad.duality K hM hD i rfl⟩

theorem abelianization_cyclic : Nonempty (Zed ≃* Group.Abelianization K.ext.π) := by
  obtain ⟨D, i, e, _, _, h⟩ := K.boundary_data ad hM
  exact ⟨e.trans (MulEquiv.ofBijective (Group.Abelianization.of.comp i.π) h)⟩

/-- If the knot group embeds in any abelian group then a meridian generates
the whole group. No choice of orientation of the meridian is needed. -/
theorem boundaryIso_of_injective {A : Type*} [CommGroup A] (f : K.ext.π →* A)
    (hf : Injective f) : BoundaryIso K.ext := by
  obtain ⟨D, i, _, hD, hi, h⟩ := K.boundary_data ad hM
  refine ⟨D, i, hD, hD ▸ K.boundary_model, hi, K.boundary_injective ad hM hD i hi, ?_⟩
  intro x
  obtain ⟨z, hz⟩ := h.2 (Group.Abelianization.of x)
  exact ⟨z, hf (congrArg (Group.Abelianization.lift f) hz)⟩

theorem boundaryIso_of_cyclic (e : K.ext.π ≃* Zed) : BoundaryIso K.ext :=
  K.boundaryIso_of_injective ad hM e.toMonoidHom e.injective

theorem cyclic_of_free (hf : IsFreeGroup K.ext.π) : Nonempty (Zed ≃* K.ext.π) := by
  obtain ⟨e⟩ := K.abelianization_cyclic ad hM
  exact cyclic_of_free_abelianization hf e

/-- Nielsen–Schreier applied to the range of the indicated homomorphism,
followed by rank one on abelianization. -/
theorem cyclic_of_injective_into_free {G : Type} [Group G] [IsFreeGroup G]
    (f : K.ext.π →* G) (hf : Injective f) : Nonempty (Zed ≃* K.ext.π) := by
  apply K.cyclic_of_free ad hM
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm

end Tubed
end Brunnian.KnotUnits
