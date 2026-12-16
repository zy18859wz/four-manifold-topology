module

public import Brunnian.AtlasSpectrum.Hurewicz

/-!
# A signed singular class represented by a loop

The loop is descended to the circle. We take the image of a generator
of the circle's integral singular H₁, allowing either sign. This test
needs no Hurewicz comparison or auxiliary realization in its definition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open CategoryTheory Multiplicative CircleMap

variable {E : Type} [TopologicalSpace E] {x y : E}

def LoopClass (g : FundamentalGroup E x) (v : Singular E) : Prop :=
  ∃ (p : Path x x) (e : ℤ ≃+ model.H₁), element p = g ∧
    Signed (ofAdd v) (ofAdd (singularMap (ofLoop p) (e 1)))

theorem transport_element (r : Path x x) (s : Path y y) (he : x = y)
    (ee : ∀ t, r t = s t) :
    (eqToIso (congrArg FundamentalGroupoid.mk he)).conj (element r) = element s := by
  subst y
  have ers : r = s := Path.ext (funext ee)
  subst s
  exact Iso.refl_conj _

theorem circle_generator (H : FirstHurewicz) :
    ∃ e : ℤ ≃+ model.H₁, ofAdd (e 1) = H.iso model (Group.Abelianization.of (element tour)) := by
  obtain ⟨b,hb⟩ := generator
  refine ⟨AddEquiv.toMultiplicative.symm
    ((Group.Abelianization.equivOfComm.trans b.abelianizationCongr).trans (H.iso model)),?_⟩
  exact congrArg (H.iso model ∘ Group.Abelianization.of) hb

namespace Realization

variable {n : ℕ} {A : Atlas n E} (P : Realization A) (H : FirstHurewicz)

theorem hurewicz_loop {e : ℤ ≃+ model.H₁}
    (he : ofAdd (e 1) = H.iso model (Group.Abelianization.of (element tour)))
    (p : Path x x) :
    ofAdd (singularMap (ofLoop p) (e 1)) =
      P.hurewicz H x (Group.Abelianization.of (element p)) := by
  let f := ofLoop p
  let a : FundamentalGroupoid.mk (f model.base) ≅ FundamentalGroupoid.mk x :=
    eqToIso (congrArg FundamentalGroupoid.mk (ofLoop_start p))
  have k : a.conj (FundamentalGroup.map f model.base (element tour)) = element p :=
    transport_element (tour.map f.continuous) p (ofLoop_start p) (ofLoop_apply p)
  have h := (native model).hurewicz_natural P H f model.base
    (Group.Abelianization.of (element tour))
  have ht := (hurewicz_native H model (Group.Abelianization.of (element tour))).trans he.symm
  refine (congrArg ofAdd ((congrArg (singularMap f ∘ toAdd) ht.symm).trans h)).trans ?_
  refine (P.hurewicz_change H a _).symm.trans ?_
  exact congrArg (P.hurewicz H x ∘ Group.Abelianization.of) k

theorem loopClass_iff (g : FundamentalGroup E x) (v : Singular E) :
    LoopClass g v ↔ Signed (ofAdd v) (P.hurewicz H x (Group.Abelianization.of g)) := by
  obtain ⟨e,he⟩ := circle_generator H
  constructor
  · rintro ⟨p,c,rfl,hv⟩
    rw [← P.hurewicz_loop H he]
    exact hv.trans ((cyclic_sign (AddEquiv.toMultiplicative c)
      (AddEquiv.toMultiplicative e)).map (AddMonoidHom.toMultiplicative (singularMap (ofLoop p))))
  · intro hv
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    have eq : element p = g := congrArg FundamentalGroup.fromPath hp
    refine ⟨p,e,eq,?_⟩
    rwa [P.hurewicz_loop H he,eq]

include P H in
theorem loopClass_change (c : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y)
    (g : FundamentalGroup E x) (v : Singular E) :
    LoopClass (c.conj g) v ↔ LoopClass g v := by
  rw [P.loopClass_iff H,P.loopClass_iff H]
  exact iff_of_eq (congrArg (Signed (ofAdd v))
    (P.hurewicz_change H c (Group.Abelianization.of g)))

end Realization
end Brunnian.Classifying
