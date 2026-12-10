import IXSilverInvariant

/-! Realizing an independently chosen, ordinary positive meridian by a
geometric cyclic cover whose based marking is that very meridian. -/
noncomputable section
open Function Set Topology
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open SeifertGeometry Kleinian TauCeti.HurewiczOne ClassicalSupply

/-- The given positive meridian is the positive generator of abelianization.
The group here uses Mathlib's composition convention. -/
def Meridian.Primitive {K : ClassicalKnot} (p : Meridian K) : Prop :=
  ∃ e : Group.Abelianization (FundamentalGroup (OpenComplement K.val) p.point) ≃* Multiplicative ℤ,
    e (Group.Abelianization.of (FundamentalGroup.fromPath (.mk p.loop))) = .ofAdd 1

private theorem meridian_ext {K : ClassicalKnot} (a b : Meridian K) (pt : a.point = b.point)
    (agree : ∀ t, a.loop t = b.loop t) : a = b := by
  cases a with | mk x m h =>
    cases b with | mk y n hn =>
      change x = y at pt
      subst y
      have same : m = n := Path.ext (funext agree)
      subst n
      rfl

/-- The constructed cover projects its marked lift to the chosen physical
oriented loop pointwise. No change of longitude, chart or meridian is used. -/
theorem cover_of_meridian {K : ClassicalKnot} (a : Meridian K) (ha : a.Primitive) :
    ∃ P : MeridianCover K.val (round 0) (round 2), meridian P = a := by
  obtain ⟨e,one⟩ := ha
  let := complement_connected K
  let U : TopologicalSpace.Opens (StandardSphere 3) :=
    ⟨(Set.range K.val)ᶜ, (isCompact_range K.property.isEmbedding.continuous).isClosed.isOpen_compl⟩
  let : ChartedSpace (Euclid 3) (OpenComplement K.val) := inferInstanceAs (ChartedSpace (Euclid 3) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 3) (OpenComplement K.val)
  let := SignedCyclicCover.manifold_semilocally 3 (OpenComplement K.val)
  let χ := e.toMonoidHom.comp Group.Abelianization.of
  let h := hurewiczHomologyAddEquiv (X:=TopCat.of (OpenComplement K.val)) a.point
  let rank : ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement K.val) := (h.symm.trans e.toAdditive).toIntLinearEquiv.symm
  let P := MeridianCover.ofCharacter K.val (round 0) (round 2) χ ⟨rank⟩ a.loop a.positive one
  refine ⟨P,meridian_ext (meridian P) a (MeridianCover.ofCharacter_basepoint K.val (round 0) (round 2) χ ⟨rank⟩ a.loop a.positive one) ?_⟩
  exact SignedCyclicCover.projection_lift χ a.loop

/-- At a knot whose Alexander homology vanishes, the vanishing of the
underlying commutator quotient is independent of every meridian and basepoint. -/
theorem subsingleton_at {K : ClassicalKnot}
    (P : MeridianCover K.val (round 0) (round 2)) (zero : Subsingleton P.AlexanderModule)
    (b : Meridian K) : Subsingleton (Invariant b) := by
  let a := meridian P
  let : Subsingleton P.AlexanderModule := zero
  let : Subsingleton (Invariant a) := (comparison P).symm.injective.subsingleton
  let e : a.group ≃* b.group := P.atPoint b.point
  have he : (commutator a.group).map e.toMonoidHom = commutator b.group :=
    map_commutator_of_surjective e.surjective
  let j := (e.subgroupMap (commutator a.group)).trans (MulEquiv.subgroupCongr he)
  let v : Invariant a ≃+ Invariant b := j.abelianizationCongr.toAdditive
  exact v.symm.injective.subsingleton

/-- The two needed conclusions of Silver–Whitten Theorem 2.2, for a single
pair of positive primitive meridians chosen with the knots. The isomorphism
is on G′/G″ with meridian conjugation. -/
def Realization : Prop := ∀ (K : ClassicalKnot) (n : ℕ), ∃ L : ClassicalKnot,
    Hyperbolic L ∧ (n:ℝ) < knotVolume L ∧
      ∃ (u : Meridian L) (v : Meridian K),
        u.Primitive ∧ v.Primitive ∧ Nonempty (Invariant u ≃ₗ[LaurentPolynomial ℤ] Invariant v)

/-- Convert one ordinary classical witness at each end to actual positive
cyclic covers, using their chosen meridians and the signed deck action. -/
theorem above (realize : Realization) (K : ClassicalKnot) (bound : ℝ) :
    ∃ J L : Covered (round 0) (round 2), J.knot = K ∧ Hyperbolic L.knot ∧
      bound < knotVolume L.knot ∧
      Nonempty (L.cover.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] J.cover.AlexanderModule) := by
  obtain ⟨n,hn⟩ := exists_nat_gt bound
  obtain ⟨L,hL,vol,u,v,hu,hv,⟨e⟩⟩ := realize K n
  obtain ⟨Q,eqQ⟩ := cover_of_meridian u hu
  obtain ⟨P,eqP⟩ := cover_of_meridian v hv
  subst u v
  exact ⟨⟨K,P.basepoint,P⟩,⟨L,Q.basepoint,Q⟩,rfl,hL,hn.trans vol,
    ⟨(comparison Q).trans (e.trans (comparison P).symm)⟩⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.cover_of_meridian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.subsingleton_at
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Realization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.above
