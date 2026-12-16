module

public import Brunnian.Geometry.Models
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Differentials in the embedded model

Along a subset the ambient derivative of an extension is not unique. Its
restriction to velocities is unique. A partition of unity selects a continuous
field of ambient linear maps with the prescribed action on all velocities.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Filter Topology
open scoped ContDiff

variable {X : Region} {f : V → V} {x : V}

def DifferentialAt (f : V → V) (X : Region) (x : V) (L : V →L[ℝ] V) : Prop :=
  ∀ (γ : ℝ → V) {v : V}, γ 0 = x → HasDerivAt γ v 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X) → HasDerivAt (f ∘ γ) (L v) 0

theorem DifferentialAt.convex (f : V → V) (X : Region) (x : V) :
    Convex ℝ {L | DifferentialAt f X x L} := by
  intro A hA B hB a b _ _ hab γ v hγ hd hm
  have ha := hA γ hγ hd hm
  have e := ha.unique (hB γ hγ hd hm)
  change HasDerivAt (f ∘ γ) (a • A v + b • B v) 0
  rw [← e,← add_smul,hab,one_smul]
  exact ha

theorem DifferentialAt.of_extension {U : Region} {g : V → V} (ho : IsOpen U)
    (hu : x ∈ U) (hg : ContDiffOn ℝ ∞ g U) (he : EqOn f g (X ∩ U)) :
    DifferentialAt f X x (fderiv ℝ g x) := by
  intro γ v hγ hd hm
  subst x
  have h := (hg.differentiableOn (by simp) _ hu).differentiableAt (ho.mem_nhds hu)
  refine (h.hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq ?_
  filter_upwards [hm,hd.continuousAt.preimage_mem_nhds (ho.mem_nhds hu)] with t ht hu'
  exact he ⟨ht,hu'⟩

theorem SmoothOn.differential (h : SmoothOn f X) :
    ∃ L : V → V →L[ℝ] V, ContinuousOn L X ∧ ∀ x ∈ X, DifferentialAt f X x (L x) := by
  classical
  let T (x : X) : Set (V →L[ℝ] V) := {L | DifferentialAt f X x.val L}
  have loc : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ g : X → V →L[ℝ] V,
      ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ T y := by
    intro x
    obtain ⟨U,ho,hx,g,hg,he⟩ := h _ x.property
    refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ho.mem_nhds hx), (fderiv ℝ g) ∘ Subtype.val,?_,fun _ hy =>
        DifferentialAt.of_extension ho hy hg he⟩
    exact (hg.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      continuous_subtype_val.continuousOn (fun _ h' => h')
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local (t := T)
    (fun x => DifferentialAt.convex f X x) loc
  let L (x : V) := if hx : x ∈ X then g ⟨x,hx⟩ else 0
  have e (x : X) : L x.val = g x := dite_eq_left x.property
  refine ⟨L,continuousOn_iff_continuous_domRestrict.mpr ?_,fun x hx => ?_⟩
  · exact (show X.domRestrict L = g from funext e).symm ▸ g.continuous
  · rw [show L x = g ⟨x,hx⟩ from e ⟨x,hx⟩]
    exact hg ⟨x,hx⟩

end Brunnian
