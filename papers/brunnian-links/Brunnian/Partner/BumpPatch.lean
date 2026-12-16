module

public import Brunnian.Geometry.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth extension of vector-valued map germs along a compact set -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology Metric
open scoped ContDiff

variable {x : V} {p f : V → V} {A C U : Region}

/-- A localized update which affects no point where the old and new
maps agree. The input map p is required to be smooth only on U. -/
theorem patch_rule (ho : IsOpen U) (hx : x ∈ U) (hp : ContDiffOn ℝ ∞ p U) :
    ∃ O : Region, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      ∀ g : V → V, ContDiff ℝ ∞ g → ∃ k : V → V, ContDiff ℝ ∞ k ∧
        EqOn k p O ∧ EqOn k g Uᶜ ∧ ∀ y, g y = p y → k y = g y := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨ball x b.rIn,isOpen_ball,mem_ball_self b.rIn_pos,
    (ball_subset_ball b.rIn_lt_rOut.le).trans (ball_subset_closedBall.trans sub),?_⟩
  intro g hg
  let k := fun y => g y + b y • (p y - g y)
  have fix : EqOn k g (closedBall x r)ᶜ := by
    intro y hy
    have z : b y = 0 := b.zero_of_le_dist (le_of_not_ge hy)
    simp [k,z]
  have sm : ContDiffOn ℝ ∞ k U :=
    hg.contDiffOn.add (b.contDiff.contDiffOn.smul (hp.sub hg.contDiffOn))
  refine ⟨k,contDiff_iff_contDiffAt.mpr ?_,?_,fix.mono (compl_subset_compl.mpr sub),?_⟩
  · intro y
    by_cases a : y ∈ U
    · exact sm.contDiffAt (ho.mem_nhds a)
    · apply hg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
        (show y ∈ (closedBall x r)ᶜ from fun h => a (sub h))] with z hz using fix hz
  · intro y hy
    simp [k,b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  · intro y e
    simp [k,e]

/-- From arbitrary ambient map germs on a set A, smooth one extension on
a neighborhood of a compact subset C. The ambient target is Euclidean. -/
theorem ambient_extension (hc : IsCompact C)
    (h : ∀ x ∈ C, ∃ U : Region, IsOpen U ∧ x ∈ U ∧
      ∃ p : V → V, ContDiffOn ℝ ∞ p U ∧ EqOn p f (A ∩ U)) :
    ∃ g : V → V, ContDiff ℝ ∞ g ∧ ∀ x ∈ C, g =ᶠ[𝓝[A] x] f := by
  classical
  choose U hu hx p hp e using fun x : C => h x x.property
  choose O ho ox ou patch using fun x : C => patch_rule (hu x) (hx x) (hp x)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover O ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,ox _⟩)
  have go (t : Finset C) : ∃ g : V → V, ContDiff ℝ ∞ g ∧
      ∀ i ∈ t, EqOn g f (A ∩ O i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id,contDiff_id,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,eg⟩ := ih
      obtain ⟨k,hk,a,b,m⟩ := patch i g hg
      refine ⟨k,hk,?_⟩
      intro j hj y hy
      rcases Finset.mem_insert.mp hj with rfl | h'
      · exact (a hy.2).trans (e _ ⟨hy.1,ou _ hy.2⟩)
      · have v := eg j h' hy
        by_cases l : y ∈ U i
        · exact (m y (v.trans (e i ⟨hy.1,l⟩).symm)).trans v
        · exact (b l).trans v
  obtain ⟨g,hg,eg⟩ := go s
  refine ⟨g,hg,fun y hy => ?_⟩
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (hs hy)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hyi)]
    with z hz hzi using eg i hi ⟨hz,hzi⟩

end Brunnian.Partner
