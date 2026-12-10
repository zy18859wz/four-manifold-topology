import IXSignedMeridians

/-! The oriented Alexander invariant from a realization theorem on ordinary
open knot groups alone. The choice of generator of the cyclic quotient is
free on each input. Comparing to tubular meridians leaves at most one
inversion, on the receiving knot. -/
noncomputable section
open Function Set Topology
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian RimIncidence OAI.AlgebraicTopology.VanKampen
open private LongReflection.unit_of_onto from VIIIKnotSigned
open private traversal_primitive from IXSignedMeridians

abbrev Derived {G : Type} [Group G] (m : G) := NormalModule (commutator G) m
/-- In an infinite cyclic abelianization, a choice of either generator. -/
def AbelianGenerator {G : Type} [Group G] (m : G) : Prop :=
  ∃ u : Group.Abelianization G ≃* Zc, u (Group.Abelianization.of m)=.ofAdd 1
/-- Only the sign of the Laurent generator on the receiving module may change. -/
def UpToInversion {G H : Type} [Group G] [Group H] (m : G) (n : H) : Prop :=
  Nonempty (Derived m ≃ₗ[LaurentPolynomial ℤ] Derived n) ∨
    Nonempty (Derived m⁻¹ ≃ₗ[LaurentPolynomial ℤ] Derived n)

/-- The input refers only to the ordinary knot groups of open complements,
their classical derived quotient, and the geometric hyperbolic volume.
Both generator choices are unconstrained by sign. The two signs can be
selected independently. No tube, local chart, meridian loop, cover, or
framing is part of the realization. -/
def GroupRealization (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (Γ : Subgroup PSL(2,ℂ)),
    IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
    Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ OpenComplement L.val) ∧
    ∃ (x : OpenComplement L.val) (y : OpenComplement K.val)
      (m : Loops (OpenComplement L.val) x) (v : Loops (OpenComplement K.val) y),
      AbelianGenerator m ∧ AbelianGenerator v ∧ Nonempty (Derived m ≃ₗ[LaurentPolynomial ℤ] Derived v)

private theorem cancel_action {G : Type} [Group G] (m : G) (x : Derived m) :
    action (commutator G) m (action (commutator G) m⁻¹ x)=x := by
  obtain ⟨z,eqn⟩:=Group.Abelianization.surjective_of (G:=commutator G) (Additive.toMul x)
  change Group.Abelianization.of z=x at eqn
  subst x
  change Group.Abelianization.of (MulAut.conjNormal m (MulAut.conjNormal m⁻¹ z))=Group.Abelianization.of z
  apply congrArg Group.Abelianization.of
  apply Subtype.ext
  change m*(m⁻¹*z.val*(m⁻¹)⁻¹)*m⁻¹=z.val
  group

/-- Change the variable to its inverse on both modules of a Laurent isomorphism. -/
def inverseBoth {G H : Type} [Group G] [Group H] (m : G) (n : H)
    (e : Derived m ≃ₗ[LaurentPolynomial ℤ] Derived n) :
    Derived m⁻¹ ≃ₗ[LaurentPolynomial ℤ] Derived n⁻¹ := by
  have comm (x : Derived m) : e (action (commutator G) m x)=action (commutator H) n (e x) := by
    rw [←variable_smul,←variable_smul]
    exact e.map_smul _ _
  apply LaurentAction.linearEquivOfIntertwines _ _ e.toAddEquiv
  intro x
  apply (action (commutator H) n).injective
  change action (commutator H) n (e (action (commutator G) m⁻¹ x))=action (commutator H) n (action (commutator H) n⁻¹ (e x))
  rw [←comm,cancel_action,cancel_action]

theorem UpToInversion.trans {G H B : Type} [Group G] [Group H] [Group B] {m : G} {n : H} {b : B}
    (h : UpToInversion m n) (k : UpToInversion n b) : UpToInversion m b := by
  unfold UpToInversion at h k ⊢
  rcases h with h|h <;> rcases k with k|k <;> obtain ⟨u⟩:=h <;> obtain ⟨v⟩:=k
  · exact Or.inl ⟨u.trans v⟩
  · exact Or.inr ⟨(inverseBoth m n u).trans v⟩
  · exact Or.inr ⟨u.trans v⟩
  · left
    exact Eq.mp (congrArg (fun z:G=>Nonempty (Derived z ≃ₗ[LaurentPolynomial ℤ] Derived b)) (inv_inv m))
      ⟨(inverseBoth m⁻¹ n u).trans v⟩

theorem transport_generator {G H : Type} [Group G] [Group H] (e : G≃*H) {m : G} {v : H}
    (hm : AbelianGenerator m) (hv : AbelianGenerator v) : UpToInversion m v := by
  obtain ⟨u,hu⟩:=hm
  obtain ⟨w,hw⟩:=hv
  let χ:= (w.toMonoidHom.comp Group.Abelianization.of).comp e.toMonoidHom
  have onto : Surjective χ:=w.surjective.comp ((Group.Abelianization.surjective_of _).comp e.surjective)
  rcases LongReflection.unit_of_onto u m hu χ onto with pos|neg
  · left
    have e₁ : Group.Abelianization.of (e m)=Group.Abelianization.of v := w.injective (pos.trans hw.symm)
    exact ⟨(Compact.congrInvariant e m).trans (sameAbelianization _ _ e₁)⟩
  · right
    have e₁ : Group.Abelianization.of (e m⁻¹)=Group.Abelianization.of v := by
      apply w.injective
      rw [map_inv e,map_inv Group.Abelianization.of,map_inv w,hw]
      exact congrArg (·⁻¹) neg
    exact ⟨(Compact.congrInvariant e m⁻¹).trans (sameAbelianization _ _ e₁)⟩

/-- For every choice of compact tube at either end of an ordinary realization,
its receiving group is still the same subgroup of PSL₂. The only possible
ambiguity in the signed Alexander comparison is a single inversion. -/
theorem all_tubes_up_to_sign (M : ProjectiveChart) (h : GroupRealization M) :
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (Γ : Subgroup PSL(2,ℂ)),
    IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
    ∀ (T:Compact.Tube L) (S:Compact.Tube K),
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ interior T.product.exterior) ∧
      UpToInversion (Compact.word T) (Compact.word S) := by
  intro K n
  obtain ⟨L,Γ,tf,pr,reg,⟨quot⟩,x,y,m,v,hm,hv,iso⟩:=h K n
  refine ⟨L,Γ,tf,pr,reg,?_⟩
  intro T S
  let :=ClassicalSupply.complement_connected K
  let :=ClassicalSupply.complement_connected L
  let f := (Compact.inclusion T).trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x).op
  let g := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (Compact.positiveMeridian S).point).op.trans (Compact.inclusion S).symm
  have first := transport_generator f (traversal_primitive T) hm
  have last := transport_generator g hv (traversal_primitive S)
  exact ⟨⟨quot.trans (TubeInterior.homeomorph T.product)⟩,(first.trans (Or.inl iso : UpToInversion m v)).trans last⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.inverseBoth
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.transport_generator
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.all_tubes_up_to_sign
