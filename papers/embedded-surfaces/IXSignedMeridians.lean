import IXSilverUniversal

/-! A selected smooth tubular realization of the ordinary oriented knot
invariant, and the exact abelian condition for changing tubular meridians.
The selected-tube statement uses only one smooth tube for each knot. -/
noncomputable section
open Function Set Topology Manifold
open scoped MatrixGroups ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian RimIncidence
open private LongReflection.unit_of_onto from VIIIKnotSigned

/-- Tubular coordinates of two-sided infinite smoothness. A compact exterior
is obtained at the unit disk in each such full product tube. -/
def Compact.Smooth {K : ClassicalKnot} (T : Compact.Tube K) : Prop :=
  ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℂ)) (𝓡 3) ∞ T.product.chart ∧
    ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ,ℂ)) ∞ T.product.chart.symm T.product.chart.target

/-- One oriented smooth compact exterior for each of the two parametrized
knots. The isomorphism is on their derived-group abelianizations with
meridian conjugation, and the geometric volume belongs to the quotient of
upper half-space modelling the receiving exterior's interior. -/
def SmoothRealization (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (T : Compact.Tube L)
      (S : Compact.Tube K) (Γ : Subgroup PSL(2,ℂ)),
    Compact.Smooth T ∧ Compact.Smooth S ∧ IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ interior T.product.exterior) ∧
      Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S)

theorem geometric_of_smooth (M : ProjectiveChart) (h : SmoothRealization M) :
    GeometricRealization M := by
  intro K n
  obtain ⟨L,T,S,Γ,_,_,tf,pr,reg,e,modules⟩:=h K n
  exact ⟨L,T,S,Γ,tf,pr,e,reg,modules⟩

/-- Equal images of the two meridians in ordinary integral abelianization
suffice for changing the action on the derived quotient. -/
def sameAbelianization {G : Type} [Group G] (m v : G)
    (h : Group.Abelianization.of m=Group.Abelianization.of v) :
    NormalModule (commutator G) m ≃ₗ[LaurentPolynomial ℤ] NormalModule (commutator G) v := by
  let d:=m*v⁻¹
  have mem:d∈commutator G:=by
    rw [←Group.Abelianization.ker_of]
    change Group.Abelianization.of (m*v⁻¹)=1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  let k:commutator G:=⟨d,mem⟩
  apply LaurentAction.linearEquivOfIntertwines _ _ (AddEquiv.refl _)
  intro x
  obtain ⟨z,e⟩:=Group.Abelianization.surjective_of (G:=commutator G) (Additive.toMul x)
  change Group.Abelianization.of z=x at e;subst x
  have eqn : MulAut.conjNormal m z = k * MulAut.conjNormal v z * k⁻¹ := by
    apply Subtype.ext;change m * z.val * m⁻¹ = (m*v⁻¹) * (v*z.val*v⁻¹) * (m*v⁻¹)⁻¹
    group
  change Group.Abelianization.of (MulAut.conjNormal m z)=Group.Abelianization.of (MulAut.conjNormal v z)
  simp [eqn]

/-- Any basepoint transport with the calibrated abelian image suffices.
In particular, this implication imposes no exact based conjugacy. -/
def compactComparison {K : ClassicalKnot} (T S : Compact.Tube K) (e : Compact.group T ≃* Compact.group S)
    (h : Group.Abelianization.of (e (Compact.word T))=Group.Abelianization.of (Compact.word S)) :
    Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S :=
  (Compact.congrInvariant e (Compact.word T)).trans (sameAbelianization _ _ h)

/-- Changing the basing by any physical path produces one of exactly two
abelian meridian coordinates, even without a comparison of chart orientations. -/
def viaPath {K : ClassicalKnot} (T S : Compact.Tube K)
    (p : Path (Compact.positiveMeridian T).point (Compact.positiveMeridian S).point) :
    Compact.group T ≃* Compact.group S :=
  (Compact.inclusion T).trans ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).op.trans (Compact.inclusion S).symm)

private theorem traversal_primitive {K : ClassicalKnot} (T : Compact.Tube K) :
    ∃ e : Group.Abelianization (Compact.group T) ≃* Zc, e (Group.Abelianization.of (Compact.word T))=.ofAdd 1 := by
  obtain ⟨f,h⟩:=PuncturedTube.primitive T
  let d:=(MulEquiv.inv' (FundamentalGroup T.product.exterior (Compact.fiber T 1))).symm.abelianizationCongr
  refine ⟨(d.trans f).trans (MulEquiv.inv _),?_⟩
  change (f (Group.Abelianization.of ((FundamentalGroup.fromPath (.mk (Compact.clock T)))⁻¹)))⁻¹=_
  rw [map_inv,map_inv,inv_inv,h]

theorem abelian_alternatives {K : ClassicalKnot} (T S : Compact.Tube K) (e:Compact.group T≃*Compact.group S) :
    Group.Abelianization.of (e (Compact.word T))=Group.Abelianization.of (Compact.word S) ∨
    Group.Abelianization.of (e (Compact.word T))=Group.Abelianization.of ((Compact.word S)⁻¹) := by
  obtain ⟨u,hu⟩:=traversal_primitive T
  obtain ⟨w,hw⟩:=traversal_primitive S
  let χ:= (w.toMonoidHom.comp Group.Abelianization.of).comp e.toMonoidHom
  have onto : Surjective χ:= w.surjective.comp ((Group.Abelianization.surjective_of _).comp e.surjective)
  rcases LongReflection.unit_of_onto u (Compact.word T) hu χ onto with pos|neg
  · exact Or.inl (w.injective (pos.trans hw.symm))
  · right;apply w.injective
    rw [map_inv (Group.Abelianization.of (G:=Compact.group S)), map_inv w]
    exact neg.trans (congrArg (·⁻¹) hw.symm)

abbrev InverseInvariant {K : ClassicalKnot} (S : Compact.Tube K) :=
  NormalModule (commutator (Compact.group S)) (Compact.word S)⁻¹

theorem invariant_alternatives {K : ClassicalKnot} (T S : Compact.Tube K)
    (p : Path (Compact.positiveMeridian T).point (Compact.positiveMeridian S).point) :
    Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S) ∨
      Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] InverseInvariant S) := by
  let e:=viaPath T S p
  rcases abelian_alternatives T S e with pos|neg
  · exact Or.inl ⟨compactComparison T S e pos⟩
  · have eq : Group.Abelianization.of (e (Compact.word T))=Group.Abelianization.of ((Compact.word S)⁻¹):=neg
    refine Or.inr ⟨(Compact.congrInvariant e (Compact.word T)).trans (sameAbelianization _ _ eq)⟩

/-- One smooth tube on each knot, allowing independent choice of the
receiver orientation in the Alexander invariant. -/
def SmoothUpToSign (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (T : Compact.Tube L)
      (S : Compact.Tube K) (Γ : Subgroup PSL(2,ℂ)),
    Compact.Smooth T ∧ Compact.Smooth S ∧ IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ interior T.product.exterior) ∧
      (Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S) ∨
       Nonempty (InverseInvariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S))

/-- A formulation with all tube choices follows from one choice as soon as
the positively oriented meridian classes agree in the common open complement. -/
theorem universal_of_abelian (M : ProjectiveChart) (h : GeometricRealization M)
    (same : ∀ (K : ClassicalKnot) (T S : Compact.Tube K)
      (p : Path (Compact.positiveMeridian T).point (Compact.positiveMeridian S).point),
      Group.Abelianization.of (viaPath T S p (Compact.word T))=Group.Abelianization.of (Compact.word S)) :
    UniversalRealization M := by
  intro K n
  obtain ⟨L,T,S,Γ,tf,pr,⟨e⟩,vol,⟨a⟩⟩:=h K n
  refine ⟨L,Γ,tf,pr,vol,?_⟩
  intro U V
  let :=ClassicalSupply.complement_connected K
  let :=ClassicalSupply.complement_connected L
  let p:=PathConnectedSpace.somePath (Compact.positiveMeridian U).point (Compact.positiveMeridian T).point
  let q:=PathConnectedSpace.somePath (Compact.positiveMeridian S).point (Compact.positiveMeridian V).point
  exact ⟨⟨(e.trans (TubeInterior.homeomorph T.product).symm).trans (TubeInterior.homeomorph U.product)⟩,
    ⟨(compactComparison U T (viaPath U T p) (same L U T p)).trans
      (a.trans (compactComparison S V (viaPath S V q) (same K S V q)))⟩⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.geometric_of_smooth
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.sameAbelianization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.compactComparison
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.abelian_alternatives
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.invariant_alternatives
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.universal_of_abelian
