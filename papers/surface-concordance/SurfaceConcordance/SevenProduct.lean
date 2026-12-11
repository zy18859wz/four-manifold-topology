import SurfaceConcordance.ProductMinimum

/-! Retain the original basepoint when a terminal map has exactly
the same value there. This is a dependent transport of the actual
minimum theorem, including all three image-track quantifiers. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped symmDiff
universe u
namespace Geometric
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) (JZ : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HW W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace HZ Z] [IsManifold JZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [ConnectedSpace Z]
 {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i}
    (asph : HasContractibleCover Z)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    {f g : C(S,space J W)} {v : S} {w : W} {b : Path w (f v).val}
    {Old : Subgroup (FundamentalGroup W w)}
    (M : Sum.Decomposition W w Z z P p Old)
    (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
    (ef : InteriorEmbedding J f)

variable (eg : InteriorEmbedding J g)
    (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (inside : surfaceImage ((inclusion J W).comp f) v b ≤ Old)
    (D : ℕ+ ↪ Coordinate (surfaceImage ((inclusion J W).comp f) v b))
    (old : ∀ i a, label (surfaceImage ((inclusion J W).comp f) v b) a = (D i).val → a ∈ Old)
    (L R : Finset ℕ+) (T : Track f g)
    (mark : m.IsMarked (T.intoAmbient (inclusion J W)))
    (value : ambientMarkedValue J C ef eg T =
      ∑ i ∈ L ∆ R, Finsupp.single (D i) 1)

variable {G K : Type*} [Group G] [Group K] (H : Subgroup G)
    (selfN : Subgroup.normalizer (H : Set G) = H)
    (j : G × K →* FundamentalGroup W (((inclusion J W).comp g) v))
    (inj : Function.Injective j) (same : w = ((inclusion J W).comp g) v)
    (im : (same ▸ Old : Subgroup (FundamentalGroup W (((inclusion J W).comp g) v))) = j.range)
    (pg : Function.Injective (FundamentalGroup.map ((inclusion J W).comp g) v))
    (surface : (FundamentalGroup.map ((inclusion J W).comp g) v).range =
      (H.prod (⊥ : Subgroup K)).map j)
    (rotations : ∀ a : K, ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient (inclusion J W)) = j (1,a))

include JZ asph M os o hn genus pi inside old mark value selfN inj im pg surface rotations in
theorem product_minimum_at (reg : InteriorGeneric J T)
    (count : totalCrossings T = ((L ∆ R).card : ℕ∞)) :
    interiorMinimum J f g = ((L ∆ R).card : ℕ∞) ∧
    (letI := euclidean J W
     IsLeast (imageCounts f g) ((L ∆ R).card : ℕ∞)) ∧
    (L ≠ R → ∀ φ : S ≃ₜ S,
    (∀ A : Track f (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
    (∀ P : Track (zeroSection (E:=ℝ) f) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
      ¬ Function.Injective P.map) ∧
    (∀ P : Track (zeroSection (E:=AddCircle (1:ℝ)) f)
        (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective P.map)) := by
  subst w
  exact product_minimum J JZ asph os o M C ef eg m hn genus pi inside D old L R T mark value
    H selfN j inj im.symm pg surface rotations reg count

end Geometric
end SurfaceConcordance
