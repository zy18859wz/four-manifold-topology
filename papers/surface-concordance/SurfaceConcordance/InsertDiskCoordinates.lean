import SurfaceConcordance.InsertDiskRadial

/-! Identify the inner open ball with a punctured sphere.
Continuity at the collapsed boundary follows by compactness. -/
noncomputable section
namespace SurfaceConcordance.Sphere.Disk
open Geometric Metric Topology Set
open scoped Manifold ContDiff Classical
variable {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] (c : Chart T)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]

theorem inner_chart (sc : SmoothChart c) (j : OpenPartialHomeomorph (Euc 3) (S × I))
    (src : j.source = univ) (sm : ContMDiffOn (𝓡 3) (cyl 2) ∞ j j.source)
    (si : ContMDiffOn (cyl 2) (𝓡 3) ∞ j.symm j.target) :
    ∃ l : OpenPartialHomeomorph (S × I) T, l.source = j '' ball 0 1 ∧
      l.target = {c.pole}ᶜ ∧ ContMDiffOn (cyl 2) (𝓡 3) ∞ l l.source ∧
      ContMDiffOn (𝓡 3) (cyl 2) ∞ l.symm l.target := by
  obtain ⟨k,ks,kt,kf,ki⟩ := sc
  let u := OpenPartialHomeomorph.univBall (0:Euc 3) 1
  have us : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ut : u.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ zero_lt_one
  have uf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ u u.source :=
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  have ui : ContMDiffOn (𝓡 3) (𝓡 3) ∞ u.symm u.target := by
    rw [ut]; exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  let m := u.trans j
  have ms : m.source = univ := by
    rw [OpenPartialHomeomorph.trans_source,us,src,preimage_univ,inter_univ]
  have mt : m.target = j '' ball 0 1 := by
    rw [OpenPartialHomeomorph.trans_target'',src,ut,univ_inter]
  have mf : ContMDiffOn (𝓡 3) (cyl 2) ∞ m m.source := sm.comp' uf
  have mi : ContMDiffOn (cyl 2) (𝓡 3) ∞ m.symm m.target := ui.comp' si
  refine ⟨m.symm.trans k,?_,?_,kf.comp' mi,mf.comp' ki⟩
  · rw [OpenPartialHomeomorph.trans_source,ks,preimage_univ,inter_univ]; exact mt
  · rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,ms,
      preimage_univ,inter_univ]; exact kt

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace T]
theorem at_infinity (l : OpenPartialHomeomorph M T) (tgt : l.target = {c.pole}ᶜ) :
    ∃ sph : C(M,T), (∀ z ∈ l.source, sph z = l z) ∧ (∀ z ∉ l.source, sph z = c.pole) := by
  let f (z : M) := if z ∈ l.source then l z else c.pole
  have same (z : M) (h : z ∈ l.source) : f z = l z := ite_eq_left h
  have pole (z : M) (h : z ∉ l.source) : f z = c.pole := ite_eq_right h
  refine ⟨⟨f,?_⟩,same,pole⟩
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z ∈ l.source
  · apply (l.continuousAt h).congr
    filter_upwards [l.open_source.mem_nhds h] with y hy using (same y hy).symm
  · rw [ContinuousAt, pole z h,Filter.tendsto_def]
    intro V hv
    obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp hv
    have kt : Wᶜ ⊆ l.target := by
      rw [tgt]; exact compl_subset_compl.mpr (singleton_subset_iff.mpr mem)
    have ck := (op.isClosed_compl.isCompact.image_of_continuousOn
      (l.continuousOn_symm.mono kt)).isClosed
    have hz : z ∉ l.symm '' Wᶜ := by
      rintro ⟨y,hy,rfl⟩; exact h (l.map_target (kt hy))
    filter_upwards [ck.isOpen_compl.mem_nhds hz] with y hy
    change f y ∈ V
    apply sub
    by_cases a : y ∈ l.source
    · rw [same y a]
      by_contra bad
      exact hy ⟨l y,bad,l.left_inv a⟩
    · rwa [pole y a]

end SurfaceConcordance.Sphere.Disk
