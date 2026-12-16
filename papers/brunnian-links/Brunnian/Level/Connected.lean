module

public import Brunnian.Level.Calculus

/-!
# Selecting the connected sublevel with given boundary

In a connected space, a closed separation of a sublevel would induce
a separation of its level. Apply this in the connected component
containing the entire level. Other ambient components can be excluded
by setting their height to 2, which is smooth since they are open.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

section Topology

variable {M : Type} [TopologicalSpace M] {C : Set M} {f : M → ℝ}

theorem sublevel_side (hc : IsConnected C) (hf : Continuous f)
    (hb : IsConnected {x | f x = 1}) (hs : {x | f x = 1} ⊆ C)
    {u v : Set M} (hu : IsClosed u) (hv : IsClosed v)
    (hd : Disjoint u v) (hcover : C ∩ {x | f x ≤ 1} ⊆ u ∪ v)
    (hbu : {x | f x = 1} ⊆ u) : C ∩ {x | f x ≤ 1} ⊆ u := by
  obtain ⟨b,hb⟩ := hb.nonempty
  intro x hx
  by_contra hn
  have hxv : x ∈ v := (hcover hx).resolve_left hn
  have cover : C ⊆ (u ∪ {p | 1 ≤ f p}) ∪ (v ∩ {p | f p ≤ 1}) := by
    intro p hp
    rcases le_total 1 (f p) with h|h
    · exact Or.inl (Or.inr h)
    exact (hcover ⟨hp,h⟩).imp Or.inl (fun hv => ⟨hv,h⟩)
  obtain ⟨p,hp,hpu,hpv,hlo⟩ := isPreconnected_closed_iff.mp hc.2 _ _
    (hu.union (isClosed_le continuous_const hf)) (hv.inter (isClosed_le hf continuous_const))
    cover ⟨b,hs hb,Or.inl (hbu hb)⟩ ⟨x,hx.1,hxv,hx.2⟩
  exact disjoint_left.mp hd
    (hpu.elim id fun hhi => hbu (le_antisymm hlo hhi)) hpv

theorem sublevel_connected (hc : IsConnected C) (hclosed : IsClosed C) (hf : Continuous f)
    (hb : IsConnected {x | f x = 1}) (hs : {x | f x = 1} ⊆ C) :
    IsConnected (C ∩ {x | f x ≤ 1}) := by
  have sub : {x | f x = 1} ⊆ C ∩ {x | f x ≤ 1} :=
    fun _ h => ⟨hs h, le_of_eq h⟩
  have hclosed' := hclosed.inter (isClosed_le hf (continuous_const (y := 1)))
  refine ⟨hb.nonempty.mono sub,
    (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed').mpr ?_⟩
  intro u v hu hv cover hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_eq hf continuous_const)).mp hb.2 u v hu hv (sub.trans cover) hd with h|h
  · exact Or.inl (sublevel_side hc hf hb hs hu hv hd cover h)
  exact Or.inr (sublevel_side hc hf hb hs hv hu hd.symm
    (cover.trans (union_comm u v).le) h)

end Topology

/-- A smooth defining function on a compact manifold can be changed
on the other connected components to keep precisely the sublevel
containing its boundary. -/
theorem select_sublevel_exact {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ f)
    (hb : IsConnected {x | f x = 1})
    (hr : ∀ x, f x = 1 → Surjective (mvfderiv (𝓡 d) f x)) :
    ∃ g : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ g ∧
      (∀ x, g x = 1 → Surjective (mvfderiv (𝓡 d) g x)) ∧
      IsCompact {x | g x ≤ 1} ∧ IsConnected {x | g x ≤ 1} ∧
      {x | g x ≤ 1} ⊆ {x | f x ≤ 1} ∧ {x | g x = 1} = {x | f x = 1} ∧
      ∀ x, f x = 1 → g =ᶠ[𝓝 x] f := by
  classical
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E d) M
  obtain ⟨b,h⟩ := hb.nonempty
  let C := connectedComponent b
  have hs : {x | f x = 1} ⊆ C := hb.subset_connectedComponent h
  have ho : IsOpen C := isOpen_connectedComponent
  have hc : IsClosed C := isClosed_connectedComponent
  let g (x : M) := if x ∈ C then f x else 2
  have onC (x : M) (hx : x ∈ C) : g =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hg : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ g := by
    intro x
    by_cases hx : x ∈ C
    · exact (hf x).congr_of_eventuallyEq (onC x hx)
    apply ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := (2 : ℝ)))
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    exact ite_eq_right hy
  have level (x : M) : g x = 1 ↔ f x = 1 := by
    by_cases hx : x ∈ C
    · rw [(onC x hx).eq_of_nhds]
    simp [g,hx,show f x ≠ 1 from fun e => hx (hs e)]
  have sub : {x | g x ≤ 1} = C ∩ {x | f x ≤ 1} := by
    ext x
    by_cases hx : x ∈ C
    · simp [g,hx]
    simp [g,hx]
  refine ⟨g,hg,?_,(isClosed_le hg.continuous continuous_const).isCompact,?_,?_,
    Set.ext level,fun x hx => onC x (hs hx)⟩
  · intro x hx
    have e := (level x).mp hx
    rw [derivative_congr (onC x (hs e))]
    exact hr x e
  · rw [sub]
    exact sublevel_connected isConnected_connectedComponent hc hf.continuous hb hs
  · rw [sub]
    exact inter_subset_right

theorem select_sublevel {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ f)
    (hb : IsConnected {x | f x = 1})
    (hr : ∀ x, f x = 1 → Surjective (mvfderiv (𝓡 d) f x)) :
    ∃ g : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ g ∧
      (∀ x, g x = 1 → Surjective (mvfderiv (𝓡 d) g x)) ∧
      IsCompact {x | g x ≤ 1} ∧ IsConnected {x | g x ≤ 1} ∧
      {x | g x ≤ 1} ⊆ {x | f x ≤ 1} ∧ {x | g x = 1} = {x | f x = 1} := by
  obtain ⟨g,hg,r,c,k,sub,eq,_⟩ := select_sublevel_exact hf hb hr
  exact ⟨g,hg,r,c,k,sub,eq⟩

end Brunnian.Level
