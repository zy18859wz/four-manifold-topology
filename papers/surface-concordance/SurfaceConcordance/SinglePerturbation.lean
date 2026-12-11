import SurfaceConcordance.SingleInputs
import SurfaceConcordance.RelativeCollars
/-! Relative approximation on one collared cylinder, keeping the whole
spacetime graph in a specified open neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

/-- Smoothness and off-diagonal transversality from two successive perturbations
relative to nested closed subcollars. -/
theorem perturb_track (A : Track f g) (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (W : Set ((S × I) × X × I)) (opW : IsOpen W) (hw : ∀ z, (z,A.map z) ∈ W) :
    ∃ B : Track f g, Generic B ∧ ∀ z, (z,B.map z) ∈ W := by
  obtain ⟨U₀,sub₀,op₀,m₀⟩ := mem_nhds_iff.mp A.bottom
  obtain ⟨U₁,sub₁,op₁,m₁⟩ := mem_nhds_iff.mp A.top
  have b₀ (t : I) (h : t ∈ U₀) (x : S) : A.map (x,t) = (f x,t) := sub₀ h x
  have b₁ (t : I) (h : t ∈ U₁) (x : S) : A.map (x,t) = (g x,t) := sub₁ h x
  have endU : ends ⊆ U₀ ∪ U₁ := by
    rintro t (rfl|h)
    · exact Or.inl m₀
    · exact Or.inr (h ▸ m₁)
  let D : Set (S × I) := Prod.snd ⁻¹' (U₀ ∪ U₁)
  have opD : IsOpen D := (op₀.union op₁).preimage continuous_snd
  have sD : ContMDiffOn (cyl 2) (cyl 4) ∞ A.map D := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    rcases hz with h | h
    · apply ((sf.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(op₀.preimage continuous_snd).mem_nhds h] with w hw using b₀ _ hw _
    · apply ((sg.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(op₁.preimage continuous_snd).mem_nhds h] with w hw using b₁ _ hw _
  have clk (z : S × I) (hz : z ∈ D) : (A.map z).2 = z.2 := by
    rcases hz with h|h
    · exact congrArg Prod.snd (b₀ _ h _)
    · exact congrArg Prod.snd (b₁ _ h _)
  have inj : InjOn A.map D := by
    intro u hu v hv eq
    have ht := (clk u hu).symm.trans ((congrArg Prod.snd eq).trans (clk v hv))
    apply Prod.ext _ ht
    rcases hu with hu | hu
    · exact fi (congrArg Prod.fst ((b₀ _ hu u.1).symm.trans (eq.trans (b₀ _ (ht ▸ hu) v.1))))
    · exact gi (congrArg Prod.fst ((b₁ _ hu u.1).symm.trans (eq.trans (b₁ _ (ht ▸ hu) v.1))))
  obtain ⟨T,ot,et,st⟩ := shrink (op₀.union op₁) endU
  obtain ⟨T',ot',et',st'⟩ := shrink ot et
  let V : Set (S × I) := Prod.snd ⁻¹' T
  let K : Set (S × I) := Prod.snd ⁻¹' closure T
  let V' : Set (S × I) := Prod.snd ⁻¹' T'
  let K' : Set (S × I) := Prod.snd ⁻¹' closure T'
  have opV : IsOpen V := ot.preimage continuous_snd
  have opV' : IsOpen V' := ot'.preimage continuous_snd
  have vk : V ⊆ K := preimage_mono subset_closure
  have v'k' : V' ⊆ K' := preimage_mono subset_closure
  have k'v : K' ⊆ V := preimage_mono st'
  have kd : K ⊆ D := preimage_mono st
  have iV := interior_maximal vk opV
  have iV' := interior_maximal v'k' opV'
  let Ω : Set ((S × I) × X × I) := W ∩ {z | z.1 ∈ V' ∨ z.2.2 ∈ Ioo 0 1}
  have op : IsOpen Ω := opW.inter ((opV'.preimage continuous_fst).union
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
  have strict (z : S × I) (n : z ∉ V') : 0 < z.2 ∧ z.2 < 1 :=
    strict_of_not_end (fun h => n (et' h))
  have ctrl (z : S × I) : (z,A.map z) ∈ Ω := by
    refine ⟨hw z,?_⟩
    by_cases h : z ∈ V'
    · exact Or.inl h
    · exact Or.inr (A.interior z.1 z.2 (strict z h).1 (strict z h).2)
  obtain ⟨b,sb,eb,cb⟩ := External.relative_smoothing (cyl 2) (cyl 4) A.map K D Ω
    (isClosed_closure.preimage continuous_snd) opD kd sD op ctrl (fun z n => by
      have h : z ∉ V' := fun hv => n (iV (k'v (v'k' hv)))
      exact ⟨cylInterior _ (strict z h),cylInterior _ ((ctrl z).2.resolve_left h)⟩)
  have ib : InjOn b V := fun _ hu _ hv eq =>
    inj (kd (vk hu)) (kd (vk hv)) ((eb (vk hu)).symm.trans (eq.trans (eb (vk hv))))
  obtain ⟨c,sc,ec,cc,rc⟩ := External.relative_pair (cyl 2) (cyl 4) b K' V Ω sb
    (isClosed_closure.preimage continuous_snd) opV k'v ib op cb (fun z n => by
      have h : z ∉ V' := fun hv => n (iV' hv)
      exact ⟨cylInterior _ (strict z h),cylInterior _ ((cb z).2.resolve_left h)⟩)
  have ca {z : S × I} (hz : z ∈ V') : c z = A.map z :=
    (ec (v'k' hz)).trans (eb (vk (k'v (v'k' hz))))
  let B : Track f g :=
    { map := c
      bottom := by
        filter_upwards [ot'.mem_nhds (et' (Or.inl rfl)),A.bottom] with t ht h x
        exact (ca (z:=(x,t)) ht).trans (h x)
      top := by
        filter_upwards [ot'.mem_nhds (et' (Or.inr rfl)),A.top] with t ht h x
        exact (ca (z:=(x,t)) ht).trans (h x)
      interior := by
        intro k t lo hi
        by_cases h : (k,t) ∈ V'
        · rw [ca h]
          exact A.interior k t lo hi
        · exact (cc (k,t)).2.resolve_left h }
  refine ⟨B,⟨sc,?_⟩,fun z => (cc z).1⟩
  intro z
  have t := double_times B fi gi z.property.1 z.property.2
  have t' := double_times B fi gi z.property.1.symm z.property.2.symm
  exact rc z.val z.property.1 (cylInterior _ t) (cylInterior _ t')
    (cylInterior _ (B.interior _ _ t.1 t.2)) z.property.2
end SurfaceConcordance.Geometric
