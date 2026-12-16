module

public import Brunnian.Branched.Separation
public import Brunnian.Geometry.Restriction

/-!
# Smooth realization of local homeomorphisms in the embedded model

Whitney embedding in a fixed Euclidean space is used here for an
arbitrary smooth atlas. Charts take values in open subsets of embedded
manifolds, so their transitions are smooth in the local-extension sense.
A local homeomorphism into a smooth manifold supplies such an atlas with
identity transitions, including at the boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Function Set TopologicalSpace

/-- A smooth atlas, with charts modeled on open parts of smooth
manifolds of the indicated dimension. Both orders of a transition are
included by requiring smoothness for all ordered pairs of charts. -/
structure Atlas (n : ℕ) (E : Type) [TopologicalSpace E] where
  model : E → Body n
  chart : ∀ i : E, OpenPartialHomeomorph E (model i).pts
  center : ∀ i, i ∈ (chart i).source
  transition : ∀ i j, ∃ f : V → V,
    SmoothOn f ((fun x => (chart i x).val) '' ((chart i).source ∩ (chart j).source)) ∧
    ∀ x ∈ (chart i).source ∩ (chart j).source, f (chart i x) = (chart j x).val

/-- External Whitney embedding theorem in dimensions at most four.
The image in `V` carries the same smooth structure as the given atlas.
Boundary is allowed. -/
def Whitney : Prop :=
  ∀ {n : ℕ}, n ≤ 4 → ∀ (E : Type) [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [PathConnectedSpace E] (A : Atlas n E),
    ∃ (M : Body n) (h : M.pts ≃ₜ E), ∀ i, ∃ f : V → V,
      IsDiff f (Subtype.val '' (h ⁻¹' (A.chart i).source)) (Subtype.val '' (A.chart i).target) ∧
      ∀ x : M.pts, h x ∈ (A.chart i).source → f x = (A.chart i (h x)).val

theorem relative_open {S : Region} {U : Set S} (h : IsOpen U) :
    ∃ W : Region, IsOpen W ∧ Subtype.val '' U = S ∩ W := by
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp h
  refine ⟨W,hW,?_⟩
  rw [← he,image_preimage_eq_inter_range,Subtype.range_coe,inter_comm]

variable {E : Type} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [PathConnectedSpace E] {n : ℕ} (Y : Body n)

/-- The smooth structure induced by a local homeomorphism admits an
embedded realization with the chosen map a local diffeomorphism. -/
theorem embedded_source (W : Whitney) (hn : n ≤ 4) (p : C(E,Y.pts))
    (hp : IsLocalHomeomorph p) :
    ∃ (M : Body n) (h : M.pts ≃ₜ E), LocalDiffOn
      (Branched.ambient (p.comp ⟨h,h.continuous⟩)) M.pts Y.pts := by
  choose e he hpe using hp
  let A : Atlas n E := {
    model := fun _ => Y
    chart := e
    center := he
    transition := fun i j => ⟨id,.id _,by
      intro x _
      change (e i x).val = (e j x).val
      rw [← hpe,← hpe]⟩ }
  obtain ⟨M,h,hh⟩ := W hn E A
  refine ⟨M,h,?_⟩
  intro x hx
  let z : M.pts := ⟨x,hx⟩
  let i := h z
  obtain ⟨f,hf,hfe⟩ := hh i
  obtain ⟨U,hU,hUs⟩ := relative_open ((A.chart i).open_source.preimage h.continuous)
  obtain ⟨R,hR,hRt⟩ := relative_open (A.chart i).open_target
  rw [hUs,hRt] at hf
  have hz : x ∈ Subtype.val '' (h ⁻¹' (A.chart i).source) := ⟨z,A.center i,rfl⟩
  refine ⟨U,R,hU,hR,(hUs.le hz).2,hf.congr ?_⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := hUs.ge hy
  rw [Branched.ambient_apply,hfe w hw]
  change (p (h w)).val = (e i (h w)).val
  rw [hpe]

end Brunnian.Classifying
