import SurfaceConcordance.JetRank
import SurfaceConcordance.SingleApproximation

/-! Choose both spatial coordinates at once. The time coordinate remains
unchanged. Whitney smoothing and the multijet perturbation are separately
controlled over the same spatial graph neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Geometric Manifold Set Topology Filter
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] {f g : C(S,X)}

theorem perturb_pair (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (A : Track f g) (Ω : Set ((S × I) × X × ℝ)) (op : IsOpen Ω)
    (inside : ∀ z, (z,(A.map z).1,0) ∈ Ω) :
    ∃ (b : C(S × I,X × ℝ)) (C : Set I), ContMDiff (cyl 2) raisedModel ∞ b ∧
      C ∈ 𝓝 (0:I) ∧ C ∈ 𝓝 (1:I) ∧
      (∀ z : S × I, z.2 ∈ C → b z = ((A.map z).1,0)) ∧
      (∀ t ∈ C, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,t)).1)) ∧
      (∀ z, (z,b z) ∈ Ω) ∧ RegularOff (𝓡 2) (𝓡 4) C (Prod.fst ∘ b) ∧
      RegularOff (𝓡 2) raisedModel C b := by
  obtain ⟨U₀,sub₀,op₀,m₀⟩ := mem_nhds_iff.mp A.bottom
  obtain ⟨U₁,sub₁,op₁,m₁⟩ := mem_nhds_iff.mp A.top
  have b₀ (t : I) (h : t ∈ U₀) (x : S) : (A.map (x,t)).1 = f x := congrArg Prod.fst (sub₀ h x)
  have b₁ (t : I) (h : t ∈ U₁) (x : S) : (A.map (x,t)).1 = g x := congrArg Prod.fst (sub₁ h x)
  have cover : ends ⊆ U₀ ∪ U₁ := by
    rintro t (rfl|h)
    · exact Or.inl m₀
    · exact Or.inr (h ▸ m₁)
  let a : C(S × I,X × ℝ) := ⟨fun z => ((A.map z).1,0),
    A.map.continuous.fst.prodMk continuous_const⟩
  let D : Set (S × I) := Prod.snd ⁻¹' (U₀ ∪ U₁)
  have sD : ContMDiffOn (cyl 2) raisedModel ∞ a D := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    rcases hz with h|h
    · apply ((ef.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_const (c:=(0:ℝ)))).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(op₀.preimage continuous_snd).mem_nhds h] with w hw using
        Prod.ext (b₀ _ hw _) rfl
    · apply ((eg.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_const (c:=(0:ℝ)))).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(op₁.preimage continuous_snd).mem_nhds h] with w hw using
        Prod.ext (b₁ _ hw _) rfl
  obtain ⟨T,ot,et,st⟩ := shrink (op₀.union op₁) cover
  let K : Set (S × I) := Prod.snd ⁻¹' closure T
  have iT : T ⊆ interior (closure T) := interior_maximal subset_closure ot
  have free (z : S × I) (hz : z ∉ interior K) :
      (cyl 2).IsInteriorPoint z ∧ raisedModel.IsInteriorPoint (a z) := by
    have iv : Prod.snd ⁻¹' T ⊆ interior K :=
      interior_maximal (preimage_mono subset_closure) (ot.preimage continuous_snd)
    exact ⟨cylInterior _ (strict_of_not_end fun h => hz (iv (et h))),
      BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨a',sm,fix,control⟩ := External.relative_smoothing (cyl 2) raisedModel a K D Ω
    (isClosed_closure.preimage continuous_snd) ((op₀.union op₁).preimage continuous_snd)
    (preimage_mono st) sD op inside free
  obtain ⟨b,sb,eq,ctrl,pr,full⟩ := External.relative_product_multijet
    (𝓡 2) (𝓡 4) 𝓘(ℝ) a' (closure T) Ω sm isClosed_closure
    (iT (et (Or.inl rfl))) (iT (et (Or.inr rfl))) op control
  have eq' (z : S × I) (h : z.2 ∈ closure T) : b z = ((A.map z).1,0) :=
    (eq z h).trans (fix h)
  refine ⟨b,closure T,sb,mem_interior_iff_mem_nhds.mp (iT (et (Or.inl rfl))),
    mem_interior_iff_mem_nhds.mp (iT (et (Or.inr rfl))),eq',?_,ctrl,pr,full⟩
  intro t ht
  rcases st ht with h|h
  · rw [show (fun x : S => (b (x,t)).1) = f from funext fun x =>
      (congrArg Prod.fst (eq' (x,t) ht)).trans (b₀ t h x)]
    exact ef
  · rw [show (fun x : S => (b (x,t)).1) = g from funext fun x =>
      (congrArg Prod.fst (eq' (x,t) ht)).trans (b₁ t h x)]
    exact eg

end SurfaceConcordance.Jet
