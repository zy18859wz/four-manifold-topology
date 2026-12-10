import OrientedKnotSupply

/-! The original input is a classical knot, with no separately supplied
cover. Realize the oriented knot-exterior abelianization by an actual
connected positive cyclic cover. -/
noncomputable section
open Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
namespace EmbeddedSurfaces.Geometry.KnotChoice
variable (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3))

/-- Usual meridional abelianization of an oriented knot exterior.
The sign is read on an oriented transverse disk in the given spheres. -/
def MeridianAbelianization : Prop := ∀ K : ClassicalKnot,PathConnectedSpace (OpenComplement K.val) ∧
  ∃ (p : OpenComplement K.val) (m : Path p p),
    IsPositiveMeridian K.val o₁ o₃ m.toContinuousMap ∧
    ∃ e : Group.Abelianization (FundamentalGroup _ p) ≃* Multiplicative ℤ,
      e (Group.Abelianization.of (FundamentalGroup.fromPath (.mk m)))=.ofAdd 1

theorem covered_of_meridian (dual : MeridianAbelianization o₁ o₃) (K : ClassicalKnot) :
    ∃ J : Covered o₁ o₃,J.knot=K := by
  obtain ⟨conn,p,m,pos,e,one⟩:=dual K
  letI:=conn
  let U : TopologicalSpace.Opens (StandardSphere 3):=⟨(Set.range K.val)ᶜ,(isCompact_range K.property.isEmbedding.continuous).isClosed.isOpen_compl⟩
  letI : ChartedSpace (Euclid 3) (OpenComplement K.val):=inferInstanceAs (ChartedSpace (Euclid 3) U)
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 3) (OpenComplement K.val)
  letI:=SignedCyclicCover.manifold_semilocally 3 (OpenComplement K.val)
  let h:=TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X:=TopCat.of (OpenComplement K.val)) p
  let rank: ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement K.val) := (h.symm.trans e.toAdditive).toIntLinearEquiv.symm
  let cover:=MeridianCover.ofCharacter K.val o₁ o₃ (e.toMonoidHom.comp Group.Abelianization.of) ⟨rank⟩ m pos one
  exact ⟨⟨K,p,cover⟩,rfl⟩

end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.covered_of_meridian
