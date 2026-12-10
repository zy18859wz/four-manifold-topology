import EmbeddedSurfaces.Geometry.Targets

/-! Naturality of oriented local classes, positive meridians and their cyclic covers. -/

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

namespace EmbeddedSurfaces.Geometry

private abbrev singularChainsFunctor :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

private abbrev chainMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y,Z)) :
    chains Y ⟶ chains Z :=
  singularChainsFunctor.map (TopCat.ofHom f)

private lemma chainMap_simplexChain {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ} (f : C(Y,Z)) (s : C(Simplex n,Y)) :
    (chainMap f).f n (simplexChain s) = simplexChain (f.comp s) := by
  exact congrArg (fun (h : ModuleCat.of ℤ ℤ ⟶ (chains Z).X n) => h 1)
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.obj (TopCat.of Z))
      (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm s))

private lemma chainMap_comp_apply {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (f : C(Y,Z)) (g : C(Z,W)) (n : ℕ) (a : (chains Y).X n) :
    (chainMap g).f n ((chainMap f).f n a) = (chainMap (g.comp f)).f n a := by
  unfold chainMap
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- A positive homeomorphism carries a positively oriented local chart to another one.
The proof transports both the absolute cycle and its local chain comparison. -/
theorem PositiveChart.map {n : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {oY : Orientation n Y} {oZ : Orientation n Z}
    {u : C(Fin n → ℝ, Y)} (hu : PositiveChart oY u) (A : Y ≃ₜ Z)
    (hA : (integralHomology n).map (TopCat.ofHom (A : C(Y,Z))) (oY 1) = oZ 1) :
    PositiveChart oZ ((A : C(Y,Z)).comp u) := by
  obtain ⟨uopen, s, hs, z, a, b, hcycle, hlocal⟩ := hu
  let f := (A : C(Y,Z))
  let p : C({y : Y // y ≠ u 0}, {w : Z // w ≠ A (u 0)}) :=
    ⟨fun y => ⟨A y.val, fun h => y.2 (A.injective h)⟩,
      (A.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let iY : C({y : Y // y ≠ u 0},Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let iZ : C({w : Z // w ≠ A (u 0)},Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let T := chainMap f
  refine ⟨A.isOpenEmbedding.comp uopen, f.comp s, fun v => congrArg A (hs v),
    (HomologicalComplex.cyclesMap T n) z, (chainMap p).f n a, T.f (n+1) b, ?_, ?_⟩
  · have hc := congrArg (fun (k : (chains Y).cycles n ⟶ (chains Z).homology n) => k z)
      (HomologicalComplex.homologyπ_naturality T n)
    change (integralHomology n).map (TopCat.ofHom f) ((chains Y).homologyπ n z) =
      (chains Z).homologyπ n ((HomologicalComplex.cyclesMap T n) z) at hc
    rw [← hc, hcycle]
    exact hA
  · have hc := congrArg (fun (k : (chains Y).cycles n ⟶ (chains Z).X n) => k z)
      (HomologicalComplex.cyclesMap_i T n)
    change (chains Z).iCycles n ((HomologicalComplex.cyclesMap T n) z) =
      T.f n ((chains Y).iCycles n z) at hc
    rw [hc, hlocal]
    change T.f n (simplexChain s + (chainMap iY).f n a + (chains Y).d (n+1) n b) =
      simplexChain (f.comp s) + (chainMap iZ).f n ((chainMap p).f n a) +
      (chains Z).d (n+1) n (T.f (n+1) b)
    simp only [map_add]
    rw [chainMap_simplexChain, chainMap_comp_apply, chainMap_comp_apply]
    exact congrArg _ (congrArg (fun (k : (chains Y).X (n+1) ⟶ (chains Z).X n) => k b)
      (T.comm (n+1) n).symm)

/-- Naturality of the sign of the transverse loop under a homeomorphism
preserving both fundamental classes. -/
theorem IsPositiveMeridian.map {k : ℕ} {Y X Y' X' : Type}
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace X']
    {f : Y → X} {g : Y' → X'} {oY : Orientation k Y} {oX : Orientation (k + 2) X}
    {oY' : Orientation k Y'} {oX' : Orientation (k + 2) X'}
    (b : Y ≃ₜ Y') (A : X ≃ₜ X') (comm : ∀ s, A (f s) = g (b s))
    (hb : (integralHomology k).map (TopCat.ofHom (b : C(Y,Y'))) (oY 1) = oY' 1)
    (hA : (integralHomology (k+2)).map (TopCat.ofHom (A : C(X,X'))) (oX 1) = oX' 1)
    {m : C(unitInterval, OpenComplement f)} (hm : IsPositiveMeridian f oY oX m) :
    IsPositiveMeridian g oY' oX'
      ((complementHomeomorph A b comm : C(OpenComplement f, OpenComplement g)).comp m) := by
  obtain ⟨u, v, hu, hv, hzero, hrange, hm⟩ := hm
  refine ⟨(b : C(Y,Y')).comp u, (A : C(X,X')).comp v, hu.map b hb, hv.map A hA,
    ?_, ?_, fun t => congrArg A (hm t)⟩
  · intro a
    exact (congrArg A (hzero a)).trans (comm _)
  · intro a w
    apply Iff.trans _ (hrange a w)
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨b.symm z, A.injective ?_⟩
      simpa only [comm, b.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass] using hz
    · rintro ⟨z, hz⟩
      exact ⟨b z, (comm z).symm.trans (congrArg A hz)⟩

namespace MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k + 2) X}

/-- Transport a positively generated covering across an oriented equivalence of
pairs. The covering space and positive deck transformation stay the same. -/
def transport {Y' X' : Type} [TopologicalSpace Y'] [TopologicalSpace X']
    {g : Y' → X'} {oY' : Orientation k Y'} {oX' : Orientation (k+2) X'}
    (P : MeridianCover f oY oX) (b : Y ≃ₜ Y') (A : X ≃ₜ X') (comm : ∀ s, A (f s) = g (b s))
    (hb : (integralHomology k).map (TopCat.ofHom (b : C(Y,Y'))) (oY 1) = oY' 1)
    (hA : (integralHomology (k+2)).map (TopCat.ofHom (A : C(X,X'))) (oX 1) = oX' 1) :
    MeridianCover g oY' oX' :=
  let e := complementHomeomorph A b comm
  { baseH1 := P.baseH1.map fun iso => iso.trans ((integralHomology 1).mapIso
        (TopCat.isoOfHomeo e)).toLinearEquiv
    total := P.total
    projection := e ∘ P.projection
    covering := P.covering.homeomorph_comp e
    onto := e.surjective.comp P.onto
    generator := ⟨P.generator.val, congrArg (fun l => e ∘ l) P.generator.property⟩
    fibers := fun x y h => P.fibers x y (e.injective h)
    lift := P.lift
    positive := P.positive.map b A comm hb hA
    endpoint := P.endpoint }

/-- An oriented equivalence of pairs preserves the first Alexander module when
the marked cover is transported along the induced complement homeomorphism. -/
def transportModuleEquiv {Y' X' : Type} [TopologicalSpace Y'] [TopologicalSpace X']
    {g : Y' → X'} {oY' : Orientation k Y'} {oX' : Orientation (k+2) X'}
    (P : MeridianCover f oY oX) (b : Y ≃ₜ Y') (A : X ≃ₜ X') (comm : ∀ s, A (f s) = g (b s))
    (hb : (integralHomology k).map (TopCat.ofHom (b : C(Y,Y'))) (oY 1) = oY' 1)
    (hA : (integralHomology (k+2)).map (TopCat.ofHom (A : C(X,X'))) (oX 1) = oX' 1) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (P.transport b A comm hb hA).AlexanderModule :=
  LinearEquiv.refl _ _

/-- A homeomorphism between two covering spaces intertwining their positive deck
transformations gives an isomorphism over the Laurent ring. -/
def equivariantModuleEquiv {j : ℕ} {Y' X' : Type}
    [TopologicalSpace Y'] [TopologicalSpace X'] {g : Y' → X'}
    {oY' : Orientation j Y'} {oX' : Orientation (j+2) X'}
    (P : MeridianCover f oY oX) (Q : MeridianCover g oY' oX')
    (e : P.total ≃ₜ Q.total)
    (he : ∀ x, e (P.generator.val x) = Q.generator.val (e x)) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Q.AlexanderModule := by
  let i := TopCat.isoOfHomeo (X := TopCat.of P.total) (Y := TopCat.of Q.total) e
  let p := TopCat.isoOfHomeo (X := TopCat.of P.total) (Y := TopCat.of P.total) P.generator.val
  let q := TopCat.isoOfHomeo (X := TopCat.of Q.total) (Y := TopCat.of Q.total) Q.generator.val
  have square : p.hom ≫ i.hom = i.hom ≫ q.hom := by
    apply TopCat.ext
    exact he
  apply LaurentAction.linearEquivOfIntertwines P.deckAction Q.deckAction
    ((integralHomology 1).mapIso i).toLinearEquiv.toAddEquiv
  intro a
  change (integralHomology 1).map i.hom ((integralHomology 1).map p.hom a) =
    (integralHomology 1).map q.hom ((integralHomology 1).map i.hom a)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← (integralHomology 1).map_comp, ← (integralHomology 1).map_comp, square]

end MeridianCover

end EmbeddedSurfaces.Geometry
