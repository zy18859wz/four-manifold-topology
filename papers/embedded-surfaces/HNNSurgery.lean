import RecognizedTower
import EmbeddedSurfaces.Algebra.HNNLongitude

/-! An explicit HNN presentation of the cut surface determines the next
homomorphism in a tower. The underlying pushout, longitude, collapse,
and surgery slope are the ones in §8. -/

namespace EmbeddedSurfaces.RecognizedTower
open Alexander HNNLongitude ProductRecognition
universe u v w
variable {R : Type w} [Group R] {P : Type v} [Group P]
variable (c : Cut R) (pres : P ≃* c.extension)
variable (s : State.{u} P) (k : MarkedGroup.{u})
variable (hc : Commute s.mark.meridian (s.pushOff (curve c pres)))
  (hyp : Conditions (K := k.carrier) s.mark (s.pushOff (curve c pres)) hc)
  (e : Group.Abelianization k.carrier ≃* RimSurgery.Cyclic)
  (hp : e (Group.Abelianization.of k.mark.meridian) = Multiplicative.ofAdd 1)
  (ℓ : k.carrier) (ε : ℤˣ) (hℓ : ℓ ∈ commutator k.carrier)

/-- Supply knot data, the old curve's reflection property, and a cut-group
presentation. Longitude insertion then supplies both the new push-off and
its required equations in the recognized tower. -/
def hnnSurgery (reflection : CurveRecovery.reflectsCyclicConjugates s.pushOff (curve c pres)) :
    Surgery s k (curve c pres) where
  commute := hc
  conditions := hyp
  abelianization := e
  positive := hp
  pushOff := HNNLongitude.pushOff c pres s.mark k.mark s.pushOff hc ℓ ε
  basing := 1
  compatible := DFunLike.congr_fun (collapse_pushOff c pres s.mark k.mark s.pushOff hc ℓ ε e hp hℓ)
  creation := by simpa using HNNLongitude.creation c pres s.mark k.mark s.pushOff hc ℓ ε
  oldConjugacy := reflection

include e hp hℓ in
/-- The explicitly constructed push-off is injective whenever the old
push-off is injective. -/
theorem injective_hnn_pushOff (hi : Function.Injective s.pushOff) :
    Function.Injective (HNNLongitude.pushOff c pres s.mark k.mark s.pushOff hc ℓ ε) := by
  intro x y hxy
  apply hi
  let r := RimSurgery.collapse (Rim.oldEdge s.mark _ hc) k.mark.meridian e hp
  have he := collapse_pushOff c pres s.mark k.mark s.pushOff hc ℓ ε e hp hℓ
  exact (DFunLike.congr_fun he x).symm.trans ((congrArg r hxy).trans (DFunLike.congr_fun he y))

end EmbeddedSurfaces.RecognizedTower

#print axioms EmbeddedSurfaces.RecognizedTower.hnnSurgery
#print axioms EmbeddedSurfaces.RecognizedTower.injective_hnn_pushOff
