import SurfaceConcordance.EightRootSphere
import SurfaceConcordance.SevenPatchFamily
import SurfaceConcordance.SevenPresented
import SurfaceConcordance.GlueDim

/-! Transport the square-root condition and the existence of a homotopy
through arbitrary successive sums with simply connected four-manifolds.
Then specialize to the rank-two summand and the round sphere products. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology Exterior Band.Family GraphBuild.Stabilize Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X W : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) ∞ W]
    [T2Space S] [T2Space X] [T2Space W]
    [SecondCountableTopology S] [SecondCountableTopology X] [SecondCountableTopology W]
    [CompactSpace S] [ConnectedSpace S] [CompactSpace X] [ConnectedSpace X]
    [CompactSpace W] [ConnectedSpace W]
    (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X) (oW : OrientedAtlas 4 W)
    {f g : C(S,X)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (H : f.Homotopy g)
    (v : S) {a b : C(S,W)} {k : ℕ} {ψ : Fin k → Rim ≃ₜ Rim}

include ef eg H oS oX oW

/-- The comparison surface and the homotopy are both carried into the final
manifold. In particular the existence clause is not vacuous. -/
theorem squareRoot_stabilized (root : SquareRootClosed (surfaceImage f v (Path.refl (f v))))
    {P : Fin k → Type} [∀ i,TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    [∀ i,ConnectedSpace (P i)] [∀ i,ChartedSpace (Euc 4) (P i)]
    [∀ i,IsManifold (𝓡 4) ∞ (P i)] [∀ i,SecondCountableTopology (P i)]
    {B : ∀ i,Disks 4 Unit (P i)}
    (p : ∀ i,P i) (triv : ∀ i,Subsingleton (FundamentalGroup (P i) (p i)))
    (smooth : ∀ i,DiskSmooth (𝓡 4) ((B i).e ()))
    (seq : SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then g x else f x)
      k P B ψ W (fun i x => if i then b x else a x)) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ a ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ b ∧
    SquareRootClosed (surfaceImage a v (Path.refl (a v))) ∧ Nonempty (a.Homotopy b) ∧
    ∀ (A : a.Homotopy b) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ E : ProductDeformation A, ∀ r t z, (E.family (r,t,z)).2 ∈ U := by
  obtain ⟨D,_⟩ := corollary_3_4 ef eg v _ oS oX root H univ isOpen_univ
    Set.ordConnected_univ (mem_univ _)
  let L := D.slicePath 1
  let K := range L
  have cl : IsClosed K := (isCompact_range L.continuous).isClosed
  have proper : K ≠ univ := by
    have d : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) (𝓡 4) L :=
      (contMDiff_fst.comp D.smoothFinish).mdifferentiable (by simp)
    obtain ⟨x,_,off⟩ := lower_dimensional_image ((𝓡∂ 1).prod (𝓡 2)) (n:=4)
      (by simp [Module.finrank_prod]) L d univ isOpen_univ ⟨f v,mem_univ _⟩
    exact fun h => off (show x ∈ K from h.symm ▸ mem_univ _)
  have left : range f ⊆ K := by
    rintro _ ⟨y,rfl⟩
    exact ⟨(0,y),L.apply_zero y⟩
  have right : range g ⊆ K := by
    rintro _ ⟨y,rfl⟩
    exact ⟨(1,y),L.apply_one y⟩
  have incl (i : Bool) (y : S) : (if i then g y else f y) ∈ K := by
    cases i
    · exact left (mem_range_self y)
    · exact right (mem_range_self y)
  obtain ⟨j,inj,loc,fix,_,M,_,_,_,_,loops,_⟩ :=
    SmoothSequence.smooth_factor p seq smooth K cl proper incl _ (left (mem_range_self v))
  let a' := protectedMap j K loc f left
  let b' := protectedMap j K loc g right
  have ea : a' = a := ContinuousMap.ext (fun y => fix false y)
  have eb : b' = b := ContinuousMap.ext (fun y => fix true y)
  rw [← ea,← eb]
  have sa := protected_embedding j K inj loc ef left
  have sb := protected_embedding j K inj loc eg right
  have newRoot : SquareRootClosed (surfaceImage a' v (Path.refl (a' v))) := by
    have eq := CarriesLoops.subgroup (g:=a') (s:=v) loops left (fun _ => rfl)
    rw [eq]
    exact root.map_of_bijective _ (old_bijective M triv)
  have ct : Continuous (j ∘ L) := continuous_iff_continuousAt.mpr (fun z =>
    (loc _ (show L z ∈ K from mem_range_self _)).contMDiffAt.continuousAt.comp
      L.continuous.continuousAt)
  let A : a'.Homotopy b' := {
    toFun := j ∘ L
    continuous_toFun := ct
    map_zero_left := fun y => congrArg j (L.apply_zero y)
    map_one_left := fun y => congrArg j (L.apply_one y) }
  exact ⟨sa,sb,newRoot,⟨A⟩,corollary_3_4 sa sb v _ oS oW newRoot⟩

attribute [local instance] sphereAtlas sphereManifold round_connected

/-- Lin–Wu application, for any pair in the homotopy class of an initial
map with the two coordinate directions as its image subgroup. This uses
actual successive sums with the product of two metric unit spheres. -/
theorem lin_wu_stabilized {f₀ : C(S,X)} (toFirst : f₀.Homotopy f)
    (split : FundamentalGroup X (f₀ v) ≃* LatticeTwo × LatticeTwo)
    (image : ∀ z, z ∈ surfaceImage f₀ v (Path.refl (f₀ v)) ↔ (split z).1 = 1)
    {B : Fin k → Disks 4 Unit PairSpace}
    (smooth : ∀ i,DiskSmooth (𝓡 4) ((B i).e ()))
    (seq : SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then g x else f x)
      k (fun _ => PairSpace) B ψ W (fun i x => if i then b x else a x)) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ a ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ b ∧
    SquareRootClosed (surfaceImage a v (Path.refl (a v))) ∧ Nonempty (a.Homotopy b) ∧
    ∀ (A : a.Homotopy b) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ E : ProductDeformation A, ∀ r t z, (E.family (r,t,z)).2 ∈ U := by
  obtain ⟨_,_,closed⟩ := split_root _ split image
  have root := squareRoot_of_homotopy v toFirst closed
  let y : PairSpace := Classical.choice inferInstance
  exact squareRoot_stabilized oS oX oW ef eg H v root (fun _ => y)
    (fun _ => pair_trivial y) smooth seq

end SurfaceConcordance.Geometric
