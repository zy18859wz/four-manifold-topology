module

public import Brunnian.Level.Shift

/-!
# Relative approximation and transversality

Mathlib provides smooth approximation with agreement on a closed
set. Choose this set as a closed neighbourhood on which the given
map is already smooth and transverse. A second perturbation achieves
global transversality by the scalar Sard theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

theorem relative_of_sard (sard : ScalarSard) : RelativeTransversality := by
  intro d F K hK h ε hε
  let U := interior {x | TransverseAt F x}
  have hu : IsOpen U := isOpen_interior
  have hku : K ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨V,hv,hkv,hvu⟩ := normal_exists_closure_subset hK.isClosed hu hku
  have hs : ContMDiffOn (𝓡 d) 𝓘(ℝ,ℂ) ∞ F U :=
    fun x hx => (show TransverseAt F x from interior_subset hx).1.contMDiffWithinAt
  have half : 0 < ε/2 := half_pos hε
  obtain ⟨G,hG,he,_⟩ := F.continuous.exists_contMDiff_approx_and_eqOn (𝓡 d) ⊤
    continuous_const (fun _ => half) isClosed_closure (hu.mem_nhdsSet.mpr hvu) hs
  have agree (x : S d) (hx : x ∈ V) : (⇑G) =ᶠ[𝓝 x] F := by
    filter_upwards [hv.mem_nhds hx] with y hy
    exact he (subset_closure hy)
  obtain ⟨ρ,h0,h1,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 d) (n := ⊤) hK.isClosed hv.isClosed_compl (disjoint_left.mpr fun _ h h' => h' (hkv h))
  have hr (x : S d) (hx : ρ x = 0) : TransverseAt G x := by
    have hxv : x ∈ V := by
      by_contra hn
      exact zero_ne_one (hx.symm.trans (h1.self_of_nhdsSet x hn))
    exact transverse_congr (interior_subset (hvu (subset_closure hxv))) (agree x hxv)
  obtain ⟨t,ht,reg⟩ := shift_transverse sard G.contMDiff ρ.contMDiff hr half
  refine ⟨shift G ρ t,reg,?_,?_⟩
  · intro x
    have hx : dist (shift G ρ t x) (G x) < ε/2 := (shift_bound G (hb x) t).trans_lt ht
    exact (dist_triangle _ (G x) _).trans_lt ((add_lt_add hx (hG x)).trans_eq (add_halves ε))
  intro x hx
  have hρ : ∀ᶠ y in 𝓝 x, ρ y = 0 := mem_nhdsSet_iff_forall.mp h0 x hx
  filter_upwards [hρ,agree x (hkv hx)] with y hy heq
  simp [shift,hy,heq]

end Brunnian.Level
