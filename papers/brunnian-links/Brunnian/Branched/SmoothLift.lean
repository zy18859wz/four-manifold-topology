module

public import Brunnian.Branched.Covers

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- Smoothness of a continuous lift through a local diffeomorphism. -/
theorem LocalDiffOn.smooth_lift {X Y A : Region} {p f : V → V}
    (h : LocalDiffOn p X Y) (m : MapsTo f A X) (c : ContinuousOn f A)
    (s : SmoothOn (p ∘ f) A) : SmoothOn f A := by
  apply SmoothOn.of_local
  intro x hx
  obtain ⟨U,W,hU,_,hfx,hd⟩ := h (f x) (m hx)
  obtain ⟨g,hg,hgf,_⟩ := hd.inverse_exists
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp c U hU
  have sub : MapsTo f (A ∩ O) (X ∩ U) := fun _ hy =>
    ⟨m hy.1,(show _ ∈ f ⁻¹' U ∩ A from he.symm ▸ And.intro hy.2 hy.1).1⟩
  have hxo : x ∈ O := (show x ∈ O ∩ A from he ▸ And.intro hfx hx).1
  refine ⟨O,hO,hxo,(hg.smooth.comp (s.mono inter_subset_left) (hd.maps.comp sub)).congr ?_⟩
  exact fun _ hy => (hgf (sub hy)).symm

end Brunnian
