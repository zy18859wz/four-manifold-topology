import EmbeddedSurfaces.Geometry.MeridianNaturality
import EmbeddedSurfaces.Geometry.NormalBoundaryGerm

/-! Positive chart meridians as classes in the exterior abelianization.
The comparison hypothesis belongs solely to the embedded oriented pair.
The choice of sign of a separate product tube need not agree with a chart. -/
noncomputable section
open Set Function ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PositiveMeridianClasses
open RimIncidence
variable {X X' : ClosedOriented 4} (F : SurfaceIn X) (G : SurfaceIn X')
abbrev E := OpenComplement F.parametrization

/-- All classes of oriented local meridians in the abelianized exterior
group at x. The chart, center and basing path are allowed to vary. -/
def classes (x : E F) : Set (Group.Abelianization (Loops (E F) x)) :=
  {k | ∃ (y : E F) (u : Arrow x y) (m : Path y y),
    IsPositiveMeridian F.parametrization F.surface.orientation X.orientation m.toContinuousMap ∧
    Group.Abelianization.of (toLoop (u ▷ .mk m ▷ u.symm))=k}

variable {F G}
/-- A homeomorphism of oriented pairs transports every oriented chart
meridian class into the target set, at any two basepoints and for every
basing of the induced exterior group isomorphism. -/
theorem mapsTo (A : X.carrier ≃ₜ X'.carrier) (b : F.surface.carrier ≃ₜ G.surface.carrier)
    (hA : Preserves (X:=X) (Y:=X') A) (hb : Preserves (X:=F.surface) (Y:=G.surface) b)
    (sq : ∀ s,A (F.parametrization s)=G.parametrization (b s)) {x : E F} {x' : E G}
    (a : Arrow x' (complementHomeomorph A b sq x)) :
    MapsTo (Based.equivalence (complementHomeomorph A b sq) a).abelianizationCongr (classes F x) (classes G x') := by
  rintro _ ⟨y,u,m,hm,rfl⟩
  let f : C(E F,E G) := complementHomeomorph A b sq
  refine ⟨f y,a ▷ u.map f,m.map f.continuous,hm.map b A sq hb hA,?_⟩
  apply congrArg Group.Abelianization.of
  change _=mapBasedLoops f a (toLoop (u ▷ .mk m ▷ u.symm))
  apply toPathClass_injective
  simp only [toPathClass_mapBasedLoops,toPathClass_toLoop,map_trans,map_rev,
    Path.Homotopic.Quotient.mk_map,rev_trans,Path.Homotopic.Quotient.trans_assoc]

private theorem fixed {K : Type*} [Group K] (e : K ≃* Zc) (φ : K ≃* K)
    {k : K} (hk : k ≠ 1) (h : φ k = k) : φ=MulEquiv.refl K := by
  let D := (e.symm.trans φ).trans e
  let j := e k
  have hj : j.toAdd ≠ 0 := by
    intro hz
    apply hk; apply e.injective
    exact (congrArg Multiplicative.ofAdd hz).trans (map_one e).symm
  have hd : D j=j := (congrArg (fun z => e (φ z)) (e.symm_apply_apply k)).trans (congrArg e h)
  have hp := MonoidHom.apply_mint Zc D.toMonoidHom j
  change D j=D (.ofAdd 1)^j.toAdd at hp
  rw [hd] at hp
  have mul := congrArg Multiplicative.toAdd hp
  change j.toAdd=j.toAdd*(D (.ofAdd 1)).toAdd at mul
  have one : (D (.ofAdd 1)).toAdd=1 := by
    exact mul_left_cancel₀ hj (show j.toAdd*(D (.ofAdd 1)).toAdd=j.toAdd*1 by simpa using mul.symm)
  ext a
  apply e.injective
  have n := MonoidHom.apply_mint Zc D.toMonoidHom (e a)
  change D (e a)=D (.ofAdd 1)^(e a).toAdd at n
  rw [show D (.ofAdd 1)=.ofAdd 1 from congrArg Multiplicative.ofAdd one] at n
  have hh : D (e a)=e a := n.trans ((MonoidHom.apply_mint Zc (MonoidHom.id _) (e a)).symm)
  exact (congrArg (fun z => e (φ z)) (e.symm_apply_apply a)).symm.trans hh

/-- A common nonzero class of all geometric positive chart meridians
forces every oriented pair homeomorphism to act identically on the
cyclic exterior abelianization. This also applies if this class equals
a negative or nonprimitive multiple of the chosen generator. -/
theorem action {F : SurfaceIn X} (h : positive X × positive F.surface) (hc : h∈compatible F)
    {x : E F} (e : Group.Abelianization (Loops (E F) x) ≃* Zc)
    (single : ∃ k ≠ 1, classes F x = {k}) (a : Arrow x (ProductTube.exteriorAction h hc x)) :
    (Based.equivalence (ProductTube.exteriorAction h hc) a).abelianizationCongr = MulEquiv.refl _ := by
  obtain ⟨k,hk,u⟩:=single
  apply fixed e _ hk
  have t := mapsTo (F:=F) (G:=F) h.1.val h.2.val h.1.property h.2.property hc a
  exact mem_singleton_iff.mp (u ▸ (t ((u.symm ▸ (mem_singleton k)))))

/-- Full correctly based push-off naturality under every orientation-preserving
pair homeomorphism, conditional on the positive chart comparison for this one
embedded surface and the usual signed normalization of its push-off. -/
theorem normalized {F : SurfaceIn X} (T : ProductTube F.parametrization) (p : F.surface.carrier)
    (e : Group.Abelianization (Loops (E F) (T.boundary (p,1))) ≃* Zc)
    (pos : e (Group.Abelianization.of (Boundary.meridian T.boundary p))=.ofAdd 1)
    (zero : (Boundary.sectionHom T.boundary p).range ≤ commutator _)
    (single : ∃ k ≠ 1, classes F (T.boundary (p,1))={k})
    (h : positive X × positive F.surface) (hc : h∈compatible F) (δ : Arrow p (h.2.val p)) :
    ∃ a : Arrow (T.boundary (p,1)) (ProductTube.exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (ProductTube.exteriorAction h hc) a
      Φ (Boundary.meridian T.boundary p)=Boundary.meridian T.boundary p ∧
      Φ.toMonoidHom.comp (Boundary.sectionHom T.boundary p)=
        (Boundary.sectionHom T.boundary p).comp (Based.equivalence h.2.val δ).toMonoidHom :=
  T.normalized_germ_positive h hc p δ e pos zero (action h hc e single)

end EmbeddedSurfaces.Geometry.PositiveMeridianClasses
#print axioms EmbeddedSurfaces.Geometry.PositiveMeridianClasses.mapsTo
#print axioms EmbeddedSurfaces.Geometry.PositiveMeridianClasses.action
#print axioms EmbeddedSurfaces.Geometry.PositiveMeridianClasses.normalized
