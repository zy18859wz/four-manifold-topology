import EmbeddedSurfaces.Topology.RimIncidence
import Mathlib.Topology.Homotopy.Product

/-! Based fundamental groups along an unbased homotopy-commuting square.
The chosen target basing follows the boundary basing and the reverse
endpoint track. Products use traversal order throughout. -/
noncomputable section
namespace EmbeddedSurfaces.Based
open OAI.AlgebraicTopology.VanKampen RimIncidence CategoryTheory
open scoped OAI.AlgebraicTopology.VanKampen
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def equivalence (f : X ≃ₜ Y) {p : X} {q : Y} (a : Arrow q (f p)) : Loops X p ≃* Loops Y q := by
  let i : FundamentalGroupoid.mk q ≅ FundamentalGroupoid.mk (f p) := (Groupoid.isoEquivHom ..).symm a
  let e := (loopEquiv f.toHomotopyEquiv p).trans i.symm.conj.op
  have eqn : ∀ z, mapBasedLoops (f : C(X,Y)) a z = e z := fun _ => rfl
  exact MulEquiv.ofBijective _ ((funext eqn).symm ▸ e.bijective)

@[simp] theorem equivalence_apply (f : X ≃ₜ Y) {p : X} {q : Y} (a : Arrow q (f p)) (z : Loops X p) :
    equivalence f a z = mapBasedLoops (f : C(X,Y)) a z := rfl

theorem compose {p : X} {q : Y} {r : Z} (f : C(X,Y)) (g : C(Y,Z))
    (a : Arrow q (f p)) (b : Arrow r (g q)) (x : Loops X p) :
    mapBasedLoops g b (mapBasedLoops f a x) = mapBasedLoops (g.comp f) (b ▷ a.map g) x := by
  apply toPathClass_injective
  simp only [toPathClass_mapBasedLoops,map_trans,map_rev,rev_trans,Path.Homotopic.Quotient.map_comp,
    Path.Homotopic.Quotient.trans_assoc]

theorem homotopy {f g : C(X,Y)} (H : f.Homotopy g) (p : X) {q : Y}
    (b : Arrow q (g p)) (x : Loops X p) :
    mapBasedLoops f (b ▷ (Path.Homotopic.Quotient.mk (H.evalAt p)).symm) x =
      mapBasedLoops g b x := by
  let t : Arrow (f p) (g p) := .mk (H.evalAt p)
  have nat : (toPathClass x).map f ▷ t = t ▷ (toPathClass x).map g :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass x)
  apply toPathClass_injective
  simp only [toPathClass_mapBasedLoops,rev_trans,rev_rev,Path.Homotopic.Quotient.trans_assoc]
  change b ▷ t.symm ▷ (toPathClass x).map f ▷ t ▷ b.symm = _
  rw [← Path.Homotopic.Quotient.trans_assoc ((toPathClass x).map f) t b.symm,nat]
  simp

theorem based_refl (f : C(X,Y)) (p : X) (x : Loops X p) :
    mapBasedLoops f (.refl (f p)) x = onLoops f p x := by
  apply toPathClass_injective
  simp [mapBasedLoops,onLoops]
  rfl

section Square
variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
    (i : C(S,E)) (A : E ≃ₜ E) (b : S ≃ₜ S) (p : S)
    (δ : Arrow p (b p)) (H : ((A : C(E,E)).comp i).Homotopy (i.comp (b : C(S,S))))

def correctedPath : Arrow (i p) (A (i p)) :=
  δ.map i ▷ (Path.Homotopic.Quotient.mk (H.evalAt p)).symm

theorem square (x : Loops S p) :
    equivalence A (correctedPath i A b p δ H) (onLoops i p x) =
      onLoops i p (equivalence b δ x) := by
  simp only [equivalence_apply,← based_refl]
  rw [compose, compose]
  simpa [correctedPath] using homotopy H p (δ.map i) x

/-- A square with a continuous boundary map suffices to compute the
actual exterior isomorphism. -/
theorem square_map (F : C(S,S)) (a : Arrow p (F p))
    (K : ((A : C(E,E)).comp i).Homotopy (i.comp F)) (x : Loops S p) :
    equivalence A (a.map i ▷ (Path.Homotopic.Quotient.mk (K.evalAt p)).symm) (onLoops i p x) =
      onLoops i p (mapBasedLoops F a x) := by
  simp only [equivalence_apply,← based_refl]
  rw [compose,compose]
  simpa using homotopy K p (a.map i) x

end Square
end EmbeddedSurfaces.Based
