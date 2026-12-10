import ArcMarkedAbelianization
import ArcMarkedNextProper
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! An unspecified polygonal comparison of a proper cut has exactly genus
one less than the original closed oriented surface, by ordinary integral H₁. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence Labels
variable {S : ClosedOriented 2} {A : Site S} {conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ}
  {a : Span A conn} {r : ℕ} (M : Comparison A conn a r)

def Comparison.firstHomology : Homology 1 S.carrier ≃ₗ[ℤ] (Fin (2*r+2) → ℤ) := by
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let x:=A.nativeBank
  let e : Additive (Group.Abelianization (FundamentalGroup S.carrier x)) ≃+ Homology 1 S.carrier :=
    hurewiczHomologyAddEquiv (X:=TopCat.of S.carrier) x
  let b := (MulEquiv.inv' (FundamentalGroup S.carrier x)).abelianizationCongr
  exact ((e.symm.trans b.toAdditive).trans M.abelianization.toAddEquiv).toIntLinearEquiv

include M in
theorem Comparison.genus_eq {g : ℕ} (h : HasGenus S g) : g=r+1 := by
  obtain ⟨f⟩:=h
  have e:=(f.symm.trans M.firstHomology).finrank_eq
  simp at e
  omega

theorem CompactComparison.genus_eq {s : Path (bank A false) (bank A true)}
    (P : CompactComparison A s r) {g : ℕ} (h : HasGenus S g) : g=r+1 :=
  P.comparison.genus_eq h

/-- Permit any rank in the compact classification premise; its exact value,
hence its positivity and the bank basis, is derived from the actual H₁. -/
theorem next_marked_unspecified (A D : Site S) (connected : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    {g : ℕ} (genus : HasGenus S g) (atleast : 2≤g) (cap : ℝ) (hc : 0<cap)
    (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀ t,traversal (AnnularCut.core D.cylinder) t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (der : HasDerivAt (A.height (traversal (AnnularCut.core D.cylinder))) v (u:ℝ)) (nz : v≠0)
    (classification : ∀ (k : ℝ) (hk : 0<k),k≤cap → let B:=A.scale k hk
      ∀ s : Path (bank B false) (bank B true), IsEmbedding s →
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) →
        ∃ n,Nonempty (CompactComparison B s n)) :
    ∃ (k : ℝ) (hk : 0<k), k≤cap ∧ ∃ M : IntrinsicCut (A.scale k hk), M.rank+1=g ∧
      let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
      freeClass w=freeClass (toPathClass M.cut.crossing) ∨ freeClass w=freeClass (toPathClass M.cut.crossing⁻¹) := by
  obtain ⟨k,hk,le,s,emb,inn,cls⟩:=next_proper_bounded A D connected u left right hit der nz cap hc
  obtain ⟨n,⟨N⟩⟩:=classification k hk le s emb inn
  have rank := N.genus_eq genus
  have nh : n≠0:=by omega
  refine ⟨k,hk,le,N.marking nh,rank.symm,?_⟩
  dsimp only at cls ⊢
  rw [N.crossing nh,inv_inv]
  exact cls.symm

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.firstHomology
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.genus_eq
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.next_marked_unspecified
