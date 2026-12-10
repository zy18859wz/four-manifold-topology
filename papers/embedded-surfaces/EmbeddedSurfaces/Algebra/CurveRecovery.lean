import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The cyclic-subgroup step of Proposition 13.1. -/

namespace EmbeddedSurfaces.CurveRecovery

variable {P G : Type*} [Group P] [Group G]

/-- The implication in Definition 7.1, for a specified cyclic subgroup in an image.
The nontriviality of the generator is imposed separately when used. -/
def reflectsCyclicConjugates (ρ : P →* G) (d : P) : Prop :=
  ∀ q : G, Subgroup.zpowers (MulAut.conj q (ρ d)) ≤ ρ.range →
    ∃ u : P, Subgroup.zpowers (MulAut.conj q (ρ d)) =
      Subgroup.zpowers (MulAut.conj (ρ u) (ρ d))

/-- Given the retracted slope equation, recover the based loop up to
conjugacy and inversion. The conjugacy condition is a separate hypothesis. -/
theorem recover_generator (ρ : P →* G) (hi : Function.Injective ρ)
    (x d : P) (hx : ¬IsOfFinOrder x) (hc : reflectsCyclicConjugates ρ d) (q : G)
    (hs : Subgroup.zpowers (ρ x) = Subgroup.zpowers (MulAut.conj q (ρ d))) :
    ∃ u : P, x = MulAut.conj u d ∨ x = MulAut.conj u d⁻¹ := by
  obtain ⟨u, hu⟩ := hc q (hs ▸ Subgroup.zpowers_le.mpr ⟨x, rfl⟩)
  have eqn : Subgroup.zpowers x = Subgroup.zpowers (MulAut.conj u d) := by
    apply Subgroup.map_injective hi
    simpa [MonoidHom.map_zpowers, MulAut.conj_apply] using hs.trans hu
  obtain h | h := (Subgroup.zpowers_eq_zpowers_iff hx).mp eqn
  · exact ⟨u, Or.inl h⟩
  · exact ⟨u, Or.inr (by simpa [MulAut.conj_apply, mul_assoc] using congrArg Inv.inv h)⟩


/-- The centre of the vertex as a subgroup of the ambient group. -/
def vertexCenter (B : Subgroup G) := B ⊓ Subgroup.centralizer (B : Set G)

theorem map_vertexCenter (B : Subgroup G) (e : G ≃* G) :
    (vertexCenter B).map e.toMonoidHom = vertexCenter (B.map e.toMonoidHom) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hcx⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    simpa only [map_mul, MulEquiv.coe_toMonoidHom] using congrArg e (hcx b hb)
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro b hb
    apply e.injective
    simpa only [map_mul, MulEquiv.coe_toMonoidHom] using hc (e b) ⟨b, hb, rfl⟩

/-- Recognizing the vertex up to conjugacy recognizes its cyclic center. -/
theorem recognize_center (B : Subgroup G) (h g : G) (e : G ≃* G)
    (hz : vertexCenter B = Subgroup.zpowers h)
    (hb : B.map e.toMonoidHom = B.map (MulAut.conj g).toMonoidHom) :
    Subgroup.zpowers (e h) = Subgroup.zpowers (MulAut.conj g h) := by
  change Subgroup.zpowers (e.toMonoidHom h) = Subgroup.zpowers ((MulAut.conj g).toMonoidHom h)
  rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers, ← hz,
    map_vertexCenter, map_vertexCenter, hb]

/-- Algebraic curve recovery at a single stage. The geometric creation-stage
calculation, the vertex recognition, and the old-stage conjugacy condition are
the three distinct inputs. -/
theorem recover_after_recognition {H : Type*} [Group H]
    (ρ : P →* G) (ρ' : P →* H) (r : H →* G)
    (hi : Function.Injective ρ) (hr : ∀ x, r (ρ' x) = ρ x)
    (f : P ≃* P) (e : H ≃* H) (he : ∀ x, e (ρ' x) = ρ' (f x))
    (d : P) (hd : ¬IsOfFinOrder (f d)) (B : Subgroup H) (h a g : H)
    (creation : Subgroup.zpowers (ρ' d) = Subgroup.zpowers (MulAut.conj a h))
    (center : vertexCenter B = Subgroup.zpowers h)
    (recognition : B.map e.toMonoidHom = B.map (MulAut.conj g).toMonoidHom)
    (slope : r h = ρ d) (oldConjugacy : reflectsCyclicConjugates ρ d) :
    ∃ u : P, f d = MulAut.conj u d ∨ f d = MulAut.conj u d⁻¹ := by
  have h₁ := congrArg (Subgroup.map e.toMonoidHom) creation
  simp only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, he, MulAut.conj_apply, map_mul,
    map_inv] at h₁
  have h₂ := congrArg (Subgroup.map (MulAut.conj (e a)).toMonoidHom)
    (recognize_center B h g e center recognition)
  simp only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h₂
  have h₃ := congrArg (Subgroup.map r) (h₁.trans h₂)
  apply recover_generator ρ hi (f d) d hd oldConjugacy (r (e a) * r g)
  simpa [MonoidHom.map_zpowers, hr, slope, MulAut.conj_apply, mul_assoc] using h₃

end EmbeddedSurfaces.CurveRecovery
