import VIIIHyperbolicAssembly
import VIIIHalfLives
import VIIIKnotClosure

/-! The geometric knot choices of Friedl and Kalfagianni do not depend
on a covering, an orientation witness or a basepoint in a complement. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply
open Rim HyperbolicIndex
local notation "Λ" => LaurentPolynomial ℤ

/-- Three as yet uninterpreted geometric invariants and their matrix
relation. The polynomial is considered only up to Laurent units. -/
structure Invariants where
  hyperbolic : ClassicalKnot → Prop
  volume : ClassicalKnot → ℝ
  seifert : ClassicalKnot → Seifert.Form → Prop
  polynomial : ClassicalKnot → Λ

structure Matrices (I : Invariants) : Prop where
  exists_matrix : ∀ K,∃ V,I.seifert K V
  alternating : ∀ K V,I.seifert K V → (V.pairing - V.pairing.transpose).det=1
  unit_determinant : ∀ K V,I.seifert K V → (IsUnit (I.polynomial K) ↔ IsUnit (matrix V.pairing).det)
  friedl : ∀ V : Seifert.Form,(V.pairing - V.pairing.transpose).det=1 →
    ∃ K W,I.hyperbolic K ∧ I.seifert K W ∧ Seifert.SEquivalent W V
  kalfagianni : ∀ n : ℕ,∃ K,I.hyperbolic K ∧ (n:ℝ)<I.volume K ∧ IsUnit (I.polynomial K)

/-- Path connectedness requires no classical knot law. -/
theorem complement_connected (K : ClassicalKnot) : PathConnectedSpace (OpenComplement K.val) := by
  letI : ConnectedSpace (StandardSphere 3) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ (by norm_num : (0:ℝ)≤1))
  apply codimensionTwo_pathConnected (A:=Euclid 1) (B:=Euclid 3) (by simp [Euclid]) K.property
  exact (isCompact_range K.property.isEmbedding.continuous).isClosed

/-- The signed meridian generates the group abelianization. The positive
geometric loop lies in an ordered chart of the pair. -/
def PositiveGenerator (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) : Prop :=
  ∀ K : ClassicalKnot, ∃ (p : OpenComplement K.val) (m : Path p p),
    IsPositiveMeridian K.val o₁ o₃ m.toContinuousMap ∧
    ∃ e : Group.Abelianization (FundamentalGroup _ p) ≃* Multiplicative ℤ,
      e (Group.Abelianization.of (FundamentalGroup.fromPath (.mk m)))=.ofAdd 1

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}

theorem meridional (pos : PositiveGenerator o₁ o₃) : MeridianAbelianization o₁ o₃ :=
  fun K=>⟨complement_connected K,pos K⟩

/-- Install positive covers only *after* choosing each ordinary
parametrized knot, using the same meridional orientation in each case. -/
def supply (I : Invariants) (M : Matrices I) (pos : PositiveGenerator o₁ o₃)
    (present : ∀ J : Covered o₁ o₃,∀ V,I.seifert J.knot V →
      Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing))
    (signedModel : ∀ J : Covered o₁ o₃,I.hyperbolic J.knot →
      ∃ m : OrientedLongModel J, OrientedCap.IncompressiblePeriphery m.representative)
    (facts : ∀ J : Covered o₁ o₃,I.hyperbolic J.knot → HyperbolicGroupFacts J.group)
    (index : Laws I.hyperbolic I.volume o₁ o₃) : Inputs o₁ o₃ where
  duality := meridional pos
  hyperbolic := I.hyperbolic
  volume := I.volume
  seifert := fun J=>I.seifert J.knot
  forms := fun J=>M.exists_matrix J.knot
  presentation := present
  friedl := by
    intro J V h _
    obtain ⟨K,W,hyp,mat,eqv⟩:=M.friedl V (M.alternating J.knot V h)
    obtain ⟨A,ka⟩:=covered_of_meridian o₁ o₃ (meridional pos) K
    exact ⟨A,W,ka ▸ hyp,ka ▸ mat,eqv⟩
  kalfagianni := by
    intro h
    obtain ⟨n,hn⟩:=exists_nat_gt h
    obtain ⟨K,hyp,vol,unit⟩:=M.kalfagianni n
    obtain ⟨V,hV⟩:=M.exists_matrix K
    obtain ⟨A,ka⟩:=covered_of_meridian o₁ o₃ (meridional pos) K
    exact ⟨A,V,ka ▸ hyp,ka ▸ hn.trans vol,ka ▸ hV,(M.unit_determinant K V hV).mp unit⟩
  rigidity := index.rigidity
  straight := signedModel
  groupFacts := facts
  index := index
def knots (I : Invariants) (M : Matrices I) (pos : PositiveGenerator o₁ o₃)
    (present : ∀ J : Covered o₁ o₃,∀ V,I.seifert J.knot V →
      Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing))
    (closure : KnotClosure.ClosureSurjective) (extend : KnotClosure.ExtendIsotopy)
    (tubular : KnotClosure.RelativeTubular)
    (peripheral : ∀ K,I.hyperbolic K → OrientedCap.IncompressiblePeriphery K)
    (facts : ∀ J : Covered o₁ o₃,I.hyperbolic J.knot → HyperbolicGroupFacts J.group)
    (index : Laws I.hyperbolic I.volume o₁ o₃) : Inputs o₁ o₃ :=
  supply I M pos present (fun J h=>KnotClosure.signed closure extend tubular J (peripheral J.knot h)) facts index
end EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply.complement_connected
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply.meridional
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply.knots
