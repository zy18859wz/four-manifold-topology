module

public import Niu

@[expose] public section
noncomputable section
namespace Niu

section Cosets
variable {G : Type*} [Group G] (H : Subgroup G)

/-- The left H-orbits on G/H have exactly the indicated double coset labels. -/
theorem orbit_label (x y : G) :
    DoubleCoset.mk H H x = DoubleCoset.mk H H y ↔
      ∃ h ∈ H, ((h * x : G) : G ⧸ H) = (y : G ⧸ H) := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hk)⟩
  · rintro ⟨h, hh, he⟩
    exact ⟨h, hh, (h*x)⁻¹ * y, QuotientGroup.eq.mp he, by group⟩

/-- Outside the core the H-action on labels is free. -/
theorem noncore_free (hm : Malnormal H) {x h : G} (hx : x ∉ H) (hh : h ∈ H)
    (he : (x : G ⧸ H) = ((h * x : G) : G ⧸ H)) : h = 1 := by
  by_contra hn
  have hi : x⁻¹ ∈ H := hm x⁻¹ h hh hn (by
    simpa only [inv_inv, mul_assoc] using QuotientGroup.eq.mp he)
  exact hx (H.inv_mem_iff.mp hi)

end Cosets

section Cover
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Deck symmetry propagates along a family of lifts. The initial map need
not be the identity. Apply to one deck transformation at a time. -/
theorem lift_commutes (hp : IsCoveringMap p) (d : E ≃ₜ E) (hd : ∀ x, p (d x) = p x)
    (F : C(unitInterval × E, E)) (hF : ∀ t x, p (F (t, d x)) = p (F (t, x)))
    (h0 : ∀ x, F (0, d x) = d (F (0, x))) (t : unitInterval) (x : E) :
    F (t, d x) = d (F (t, x)) := by
  have he : (fun s : unitInterval => F (s, d x)) = fun s => d (F (s, x)) := by
    refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (h0 x)
    ext s
    exact (hF s x).trans (hd _).symm
  exact congrFun he t

end Cover
end Niu
