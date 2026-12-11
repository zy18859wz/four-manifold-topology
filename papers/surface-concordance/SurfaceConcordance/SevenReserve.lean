import SurfaceConcordance.SevenFamily
import SurfaceConcordance.GlueSixSequence
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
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

/-- Keep the whole circle over each possible spatial position, including
the entire rotation of any terminal embedding in the aspherical product. -/
def sweepSet (f : C(S,P)) (Z : Set P) : Set (P × Ang) :=
  Prod.fst ⁻¹' ((interior Z)ᶜ ∪ range f)

theorem sweep_proper (base : f v ∈ interior Z)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    IsClosed (sweepSet f Z) ∧ (sweepSet f Z).Nonempty ∧ sweepSet f Z ≠ univ := by
  have cl := isOpen_interior (s:=Z) |>.isClosed_compl
  refine ⟨(cl.union (isCompact_range f.continuous).isClosed).preimage continuous_fst,
    ⟨(f v,0),.inr (mem_range_self v)⟩,?_⟩
  obtain ⟨x,hx,ex⟩ := lower_dimensional_image (𝓡 2) (n:=3) (by simp [Euc]) f
    (ef.contMDiff.mdifferentiable (by simp)) _ isOpen_interior ⟨_,base⟩
  intro eq
  have h : (x,0) ∈ sweepSet f Z := eq.symm ▸ mem_univ _
  exact h.elim (fun o => o hx) ex

theorem sweep_contains (wit : SpatialWitness ef Z v t C B disj sm D) :
    let ε := zero_embedding ef
    range (zero f) ⊆ sweepSet f Z ∧ (∀ n, range (B n).P ⊆ sweepSet f Z) ∧
    ∀ L x θ, ((member B L disj sm ε x).1,θ) ∈ sweepSet f Z := by
  obtain ⟨_,inside,_,_,_,_,zone,_,_,pairs⟩ := wit
  refine ⟨?_,fun n _ h => .inl (fun a => (inside n h).1 (interior_subset a)),?_⟩
  · rintro _ ⟨x,rfl⟩
    exact .inr (mem_range_self x)
  · intro L x θ
    by_cases hx : f x ∈ Z
    · have eq := (pairs L L).2.2.2.1 x hx 0
      have left := (track B L L disj sm (zero_embedding ef)).bottom.self_of_nhds x
      have q : member B L disj sm (zero_embedding ef) x = zero f x :=
        congrArg Prod.fst (left.symm.trans eq)
      exact .inr ⟨x,(congrArg Prod.fst q).symm⟩
    · exact .inl (fun h => hx (((zone L x).2).mp (interior_subset h)))

end SurfaceConcordance.GraphBuild.Separation
