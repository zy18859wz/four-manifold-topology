module

public import Brunnian.AppendixTube.Cut

/-!
# Restricting a Seifert manifold to a regular sublevel

When a smooth strict upper cut removes the old boundary, the new
boundary is the regular level of the cut on the old carrier. The
orientable ambient extension and its embedding remain unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

attribute [local instance] Seifert.topology Seifert.hausdorff Seifert.countable
  Seifert.charts Seifert.manifold

theorem submanifold {n : ℕ} (V : Seifert n) {P Q : Set (S (n+2))} {b : S (n+2) → ℝ}
    (hb : ContMDiff (𝓡 (n+2)) 𝓘(ℝ,ℝ) ∞ b)
    (sep : ∀ x ∈ V.boundary, 0 < b x)
    (p : ∀ x, x ∈ P ↔ x ∈ V.carrier ∧ b x ≤ 0)
    (q : ∀ x, x ∈ Q ↔ x ∈ V.carrier ∧ b x = 0)
    (cp : IsCompact P) (cn : IsConnected P)
    (reg : ∀ x : V.M, V.f x ∈ Q →
      Surjective (mvfderiv (𝓡 (n+1)) (b ∘ V.f) x)) :
    ∃ W : Seifert n, W.carrier = P ∧ W.boundary = Q := by
  let a (x : V.M) := V.height x - 1
  let g := Cut.height a (b ∘ V.f)
  have s (x : V.M) (e : a x = 0) : 0 < (b ∘ V.f) x :=
    sep _ ⟨x,sub_eq_zero.mp e,rfl⟩
  have k : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ a := V.smooth.sub contMDiff_const
  have l := hb.comp V.embedded.contMDiff
  have inside (x : V.M) : V.f x ∈ V.carrier ↔ a x ≤ 0 := by
    rw [Seifert.carrier,V.embedded.isEmbedding.injective.mem_set_image]
    exact sub_nonpos.symm
  have m (x : V.M) : g x ≤ 1 ↔ V.f x ∈ P := by
    rw [p,inside]
    exact Cut.cut_le _ _
  have e (x : V.M) : g x = 1 ↔ V.f x ∈ Q := by
    rw [q,inside]
    refine (Cut.cut_eq (s x)).trans ⟨fun h => ⟨h.1.le,h.2⟩,?_⟩
    rintro ⟨u,v⟩
    exact ⟨lt_of_le_of_ne u (fun w => (s x w).ne' v),v⟩
  have image : V.f '' {x | g x ≤ 1} = P := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (m x).mp h
    intro v
    obtain ⟨x,_,rfl⟩ := ((p y).mp v).1
    exact ⟨x,(m x).mpr v,rfl⟩
  have edge : V.f '' {x | g x = 1} = Q := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (e x).mp h
    intro v
    obtain ⟨x,_,rfl⟩ := ((q y).mp v).1
    exact ⟨x,(e x).mpr v,rfl⟩
  have c : IsCompact {x | g x ≤ 1} := by
    rw [V.embedded.isEmbedding.isCompact_iff,image]
    exact cp
  have t : IsConnected {x | g x ≤ 1} := by
    rw [← image] at cn
    exact ⟨image_nonempty.mp cn.nonempty,
      V.embedded.isEmbedding.isInducing.isPreconnected_image.mp cn.2⟩
  have r (x : V.M) (h : g x = 1) : Surjective (mvfderiv (𝓡 (n+1)) g x) := by
    rw [show mvfderiv (𝓡 (n+1)) g x = _ from Cut.derivative k l s h]
    exact reg x ((e x).mp h)
  let W : Seifert n := { V with
    height := g
    smooth := Cut.smooth k l s
    regular := r
    compact := c
    connected := t }
  exact ⟨W,image,edge⟩

end Brunnian.AppendixTube
