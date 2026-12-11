import SurfaceConcordance.SevenPersists
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Separation Exterior
open SmoothInterior CircleCount
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold angularAtlas angularManifold productAtlas productManifold
variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S] {f : C(S,P)}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P} {v : S}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}


variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    {p : ∀ r,R r}
variable [∀ r,ConnectedSpace (R r)] [∀ r,ChartedSpace (Euc 4) (R r)]
    [∀ r,IsManifold (𝓡 4) ∞ (R r)] [∀ r,SecondCountableTopology (R r)]
    {T : ∀ r,Disks 4 Unit (R r)} {ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim}

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [IsManifold (𝓡 4) ∞ X]
    {A : P × Ang → X} {δ : Disks 4 Unit (P × Ang)} {τ : Disks 4 Unit PairSpace}
    {rimMap : Rim4 ≃ₜ Rim4} {d : C(Round,X)} {y : Round}
    {old F : C(S,X)} {eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F}
    {E : ℕ+ → Patch F} {de : Pairwise fun l k => Disjoint (range (E l).P) (range (E k).P)}
    {se : ∀ n,(E n).Smooth}
    {s : S} {O U : Set S} {path : Path v s}

theorem stabilized_region
    (G : Step X δ τ rimMap) (eδ : Extension δ) (eτ : Extension τ)
    (l : ExteriorMap δ G.base A) (av : ∀ z ∈ range (δ.e ()), z.2 ∉ closedArc)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (wit : SpatialWitness ef Z v t C B disj sm D)
    (patches : ∀ n,(E n).j = (B n).j ∧ (E n).active = (B n).active ∧
      ∀ z,(E n).P z = A ((B n).P z))
    (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (de : Pairwise fun l k => Disjoint (range (E l).P) (range (E k).P))
    (se : ∀ n,(E n).Smooth)
    (L J : Finset ℕ+) (p : ∀ r,R r) (smooth : ∀ r, DiskSmooth (𝓡 4) ((T r).e ()))
    (a b : C(S,W))
    (seq : SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then
      member E J de se eF x else member E L de se eF x)
      k R T ψ W (fun i x => if i then b x else a x)) :
    ∃ (K : Set (P × Ang)) (V : Set X) (j : X → W), K ⊆ (range (δ.e ()))ᶜ ∧
      (univ ×ˢ short) ⊆ K ∧ A '' K ⊆ V ∧
      range F ⊆ V ∧ (∀ n, range (E n).P ⊆ V) ∧ range d ⊆ V ∧
      Retained K A V j ∧
      (∀ x, j (member E L de se eF x) = a x) ∧ (∀ x, j (member E J de se eF x) = b x) := by
  letI := round_connected
  obtain ⟨K,V,_,off,wide,comp,sub,fv,dv,gap⟩ := protected_sets G l av F eF d hd
  have ne : V.Nonempty := ⟨_,fv (mem_range_self v)⟩
  have init := retain_first G eδ eτ l off gap
  let path (r) := chart_pathConnected (M:=R r) (𝓡 4)
  let ext (r) := (External.disk_extension (by decide) (𝓡 4) (T r) (fun _ => smooth r)).some
  obtain ⟨j,ok,fix⟩ := seq.retain_stabilized p (fun _ => inferInstance) path ext init comp ne sub
  refine ⟨K,V,j,off,wide,sub,fv,?_,dv,ok,fix false,fix true⟩
  rintro n _ ⟨z,rfl⟩
  exact sub ⟨(B n).P z,wide ⟨mem_univ _,(wit.2.1 n (mem_range_self z)).2⟩,((patches n).2.2 z).symm⟩

end SurfaceConcordance.GraphBuild.Stabilize
