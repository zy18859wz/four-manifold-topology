module

public import Brunnian.Links.FixedMeridian

/-!
# Basing under restriction and extension

A commuting square of maps and an isomorphism on fundamental groups
let us prescribe a basing on the unknown horizontal arrow. This works
in both directions without requiring the given maps to fix basepoints.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {X A : Four} {f g : V → V}

theorem Motion.induces_id {R : Region} (H : Motion true X.pts R) (s : R ⊆ X.pts) :
    Induces X X H.last (MonoidHom.id X.π) :=
  (H.fixed_complement (C := ∅) (O := X) s sdiff_empty.symm
    (fun _ _ x hx => (notMem_empty x hx).elim) (empty_subset _)).2

theorem Induces.extend_square (i : Emb A X) (hi : Surjective i.π)
    {a : A.π →* A.π} {b : X.π →* X.π}
    (ha : Induces A A f a) (hg : IsEmb g X.pts X.pts)
    (e : EqOn (g ∘ i.f) (i.f ∘ f) A.pts)
    (c : ∀ y, b (i.π y) = i.π (a y)) :
    Induces X X g b := by
  let d := Emb.ofMap X X hg
  obtain ⟨z,hz⟩ := ((d.induced.comp i.induced).congr e).conjugate (i.induced.comp ha)
  have eq : (MulAut.conj z).toMonoidHom.comp d.π = b := by
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hi x
    exact (hz y).symm.trans (c y).symm
  rw [← eq]
  exact d.induced.conj z

theorem Induces.restrict_square (i : Emb A X) (hi : Bijective i.π)
    {a : A.π →* A.π} {b : X.π →* X.π}
    (hb : Induces X X g b) (hf : IsEmb f A.pts A.pts)
    (e : EqOn (g ∘ i.f) (i.f ∘ f) A.pts)
    (c : ∀ y, b (i.π y) = i.π (a y)) :
    Induces A A f a := by
  let d := Emb.ofMap A A hf
  obtain ⟨z,hz⟩ := ((i.induced.comp d.induced).congr e.symm).conjugate (hb.comp i.induced)
  obtain ⟨w,rfl⟩ := hi.2 z
  have eq : (MulAut.conj w).toMonoidHom.comp d.π = a := by
    apply MonoidHom.ext
    intro y
    apply hi.1
    change i.π (w * d.π y * w⁻¹) = _
    rw [map_mul,map_mul,map_inv,← c]
    exact (hz y).symm
  rw [← eq]
  exact d.induced.conj w

namespace Realization

def pull (e : A.π ≃* X.π) (α : X.π ≃* X.π) : A.π ≃* A.π :=
  e.trans (α.trans e.symm)

theorem pull_commutes (e : A.π ≃* X.π) (α : X.π ≃* X.π) (y : A.π) :
    α (e y) = e (pull e α y) :=
  (e.apply_symm_apply (α (e y))).symm

end Realization
end Brunnian
