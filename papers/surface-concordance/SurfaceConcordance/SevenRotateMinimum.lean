import SurfaceConcordance.SevenRotateBound
import SurfaceConcordance.BandSixSpatial

/-! No external decomposition or markedness hypothesis for a competitor.
The family sum is the one in the pointed product cover from spatial_family. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff symmDiff
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) N]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ N]
    [T2Space S] [T2Space N] [SecondCountableTopology S] [SecondCountableTopology N]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S] [ConnectedSpace N]
    {f : C(S,N)}
attribute [local instance] productAtlas productManifold
variable (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ n, (B n).Smooth)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (zero f))
    (v : S) (away : ∀ n, v ∉ (B n).active)
    (pi : Function.Injective (FundamentalGroup.map f v))
    (selfN : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (asph : HasContractibleCover (N × Ang))
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (C : SubgroupCover (zero f v) (baseGroup (zero f) v))
    (D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)) (L R : Finset ℕ+)
    (value : vector B disj L R sm ef (ContinuousMap.id _) Function.injective_id v
      (Path.refl (zero f v)) C = ∑ k ∈ L ∆ R, Finsupp.single (D k) 1)

include away pi selfN asph hn genus value in
theorem member_minimum :
    let u := member B L disj sm ef
    let g := member B R disj sm ef
    cW u g = ((L ∆ R).card : ℕ∞) ∧
    IsLeast (imageCounts u g) ((L ∆ R).card : ℕ∞) ∧
    (L ≠ R → ∀ φ : S ≃ₜ S,
      (∀ A : Track u (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
      (∀ P : Track (zeroSection (E:=ℝ) u) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
        ¬ Function.Injective P.map) ∧
      (∀ P : Track (zeroSection (E:=AddCircle (1:ℝ)) u)
          (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective P.map)) := by
  let i := ContinuousMap.id (N × Ang)
  let u := member B L disj sm ef
  let g := member B R disj sm ef
  let T := track B L R disj sm ef
  let b := constant_access B disj L sm ef i v away
  let e := image_member B disj L sm ef i v away
  let C' := remarked C e
  let D' := transportCoordinates e D
  have eu := member_embedding B disj L sm ef
  have eg := member_embedding B disj R sm ef
  have p := member_pi B disj sm ef v away pi L
  obtain ⟨m,hm,_⟩ := family_marked B disj L R sm ef i v away C
  have marked : m.IsMarked T := hm
  have sum : markedValue (f:=u) (g:=g) (v:=v) (b:=b) C'
      eu.isEmbedding.injective eg.isEmbedding.injective eu.contMDiff eg.contMDiff T =
      ∑ k ∈ L ∆ R, Finsupp.single (D' k) 1 := by
    letI := chart_locallyPathConnected (M:=N × Ang) (𝓡 4)
    have eq := vector_continuous B disj L R sm ef i v away C IsEmbedding.id
    exact eq.symm.trans ((congrArg (transportVector e) value).trans (transport_sum e D (L ∆ R)))
  have correct (φ : S ≃ₜ S) (A : Track u (g.comp (homeoMap φ))) :
      ∃ K : Track (g.comp (homeoMap φ)) g, Function.Injective K.map ∧
        m.IsMarked (Concat.concat A K) := by
    obtain ⟨K,emb,hk,_⟩ := member_correction B disj sm ef v away pi selfN
      L R hn genus C' m marked φ A
    exact ⟨K,emb,hk⟩
  have best := least (f:=u) (g:=g) (v:=v) (b:=b) C' eu eg asph hn genus p m T marked
    D' L R sum correct (generic B disj L R sm ef) (count B disj L R sm ef)
  exact ⟨best.1,best.2,no_products (f:=u) (g:=g) (v:=v) (b:=b) C' eu eg asph hn genus p
    m T marked D' L R sum correct⟩

end SurfaceConcordance.GraphBuild.Separation.Rotate
