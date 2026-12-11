import SurfaceConcordance.SevenRotateWitness
import SurfaceConcordance.EightHeilGroup

/-! Corrected dependency path for SevenRotateWitness. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold Filter
open scoped Manifold ContDiff symmDiff
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    {f : C(S,P)} {v : S}

attribute [local instance] productAtlas productManifold
variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S]
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

theorem witness_theorem_checked (os : OrientedAtlas 2 S) (op : OrientedAtlas 3 P)
    (asph : HasContractibleCover P) (nonsep : IsPathConnected (range f)ᶜ)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map f v))
    (wit : SpatialWitness ef Z v t C B disj sm D) :
    let ε := zero_embedding ef
    let F := fun L => member B L disj sm ε
    Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v ∧
    Function.Injective (surfaceHom (zero f) v (Path.refl (zero f v))) ∧
    baseGroup (zero f) v ≠ ⊤ ∧ ¬ (baseGroup (zero f) v).Normal ∧
    (∀ L, Function.Injective (FundamentalGroup.map (F L) v) ∧
      ∃ a : Path (zero f v) (F L v), (∀ r, a r = zero f v) ∧
        surfaceHom (F L) v a = surfaceHom (zero f) v (Path.refl (zero f v))) ∧
    ∀ L R : Finset ℕ+,
      cW (F L) (F R) = ((L ∆ R).card : ℕ∞) ∧
      IsLeast (imageCounts (F L) (F R)) ((L ∆ R).card : ℕ∞) ∧
      (L ≠ R → ∀ φ : S ≃ₜ S,
        (∀ A : Track (F L) ((F R).comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
        (∀ A : Track (zeroSection (E:=ℝ) (F L)) (zeroSection (E:=ℝ) ((F R).comp (homeoMap φ))),
          ¬ Function.Injective A.map) ∧
        (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) (F L))
            (zeroSection (E:=AddCircle (1:ℝ)) ((F R).comp (homeoMap φ))),
          ¬ Function.Injective A.map)) ∧
      ∃ U : C(S × I,(P × Ang) × Euc 2), ContMDiff (cyl 2) planeModel ∞ U ∧
        (∀ᶠ r in 𝓝 (0:I), ∀ x, U (x,r) = (F L x,0)) ∧
        (∀ᶠ r in 𝓝 (1:I), ∀ x, U (x,r) = (F R x,0)) ∧
        ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => U (x,r)) := by
  obtain ⟨away,_,labels,_,_,emb,_,_,_,pairs⟩ := wit
  obtain ⟨p,outside,sq⟩ := spatial_root _ (D 1) (labels 1)
  have sn := spatial_normalizer_checked os op asph ef nonsep v hn genus pi p outside sq
  let ε := zero_embedding ef
  obtain ⟨pin,proper,nn,each⟩ := common_group B disj sm ε v away pi sn p outside
  refine ⟨sn,pin,proper,nn,?_,?_⟩
  · intro L
    exact ⟨(each L).2.2,constant_access B disj L sm ε (ContinuousMap.id _) v away,
      (each L).1,(each L).2.1⟩
  intro L R
  obtain ⟨_,_,_,_,_,_,_,val⟩ := pairs L R
  obtain ⟨minimal,attained,no⟩ := member_minimum B disj sm ε v away pi sn
    (prod_asph asph circle_asph) hn genus C D L R val
  exact ⟨minimal,attained,no,plane_isotopy (emb L) (emb R) (track B L R disj sm ε)⟩

end SurfaceConcordance.GraphBuild.Separation.Rotate
