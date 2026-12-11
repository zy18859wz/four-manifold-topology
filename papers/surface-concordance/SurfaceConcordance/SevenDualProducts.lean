import SurfaceConcordance.DualMinimum
import SurfaceConcordance.ImageProducts

/-! Combine the minimum for arbitrary generic image tracks with the three
continuous image nonconcordance conclusions for the same common dual,
lift, comparison track and coordinates. -/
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
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (asph : HasContractibleCover Z) (M : Sum.Decomposition W w Z z P p Old)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    {f : C(S,space J W)} {v : S} (hw : w ∈ J.interior W) {b : Path w (f v).val}
    (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
    (ef : InteriorEmbedding J f)

variable {g : C(S,space J W)} (eg : InteriorEmbedding J g)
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
variable {K : Type*} [TopologicalSpace K] [ChartedSpace (Euc 2) K] [IsManifold (𝓡 2) ∞ K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (d : C(K,space J W)) (ed : InteriorEmbedding J d)
    (liftD : C(K,C.Total)) (projD : (C.projection : C.Total → W) ∘ liftD = (inclusion J W).comp d)
    (uniqueF : (range f ∩ range d).Subsingleton) (uniqueG : (range g ∩ range d).Subsingleton)
    (meetsF : ∃ s t, C.preferred ((inclusion J W).comp f) v b s = liftD t)
    (meetsG : ∃ s t, m.terminal s = liftD t)
    (regular : letI := euclidean J W
               ∀ z : S × K, f z.1 = d z.2 →
                 NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z)

include JZ asph M os o hw hn genus pi inside old mark value ed projD uniqueF uniqueG meetsF meetsG regular in
theorem dual_minimum_products (reg : InteriorGeneric J T)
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
  have h := dual_minimum J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark
    value d ed liftD projD uniqueF uniqueG meetsF meetsG regular reg count
  exact ⟨h.1, h.2, dual_nonconcordance J JZ asph M os o hw C ef eg m hn genus pi inside D old
    L R T mark value d ed liftD projD uniqueF uniqueG meetsF meetsG regular⟩

end Geometric
end SurfaceConcordance
