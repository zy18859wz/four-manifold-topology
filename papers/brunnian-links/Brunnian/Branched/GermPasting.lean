module

public import Brunnian.Branched.Germs

/-!
# Pasting compatible germs along a compact subset

Only local compatibility near the subset is required. A finite family
of smaller closed neighborhoods makes it possible to choose different
representatives at different points without changing any prescribed germ.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

variable {X K : Region}

theorem paste_germs (hk : IsCompact K) (U : K → Region) (r : K → V → V)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, i.val ∈ U i)
    (he : ∀ i j, ∀ x ∈ K, x ∈ U i → x ∈ U j → r i =ᶠ[𝓝[X] x] r j) :
    ∃ f : V → V, ∀ i : K, f =ᶠ[𝓝[X] i.val] r i := by
  classical
  choose W hw hwc hwu using fun i =>
    exists_mem_nhds_isClosed_subset ((ho i).mem_nhds (hc i))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i => interior (W i))
    (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hw ⟨x,hx⟩)⟩)
  let C (z : V) := ∃ j ∈ s, z ∈ W j
  let f (z : V) := if h : C z then r h.choose z else z
  refine ⟨f,fun i => ?_⟩
  have h : ∀ᶠ z in 𝓝[X] i.val, ∀ j ∈ s, z ∈ W j → r j z = r i z := by
    refine (eventually_all_finset s).mpr (fun j _ => ?_)
    by_cases hj : i.val ∈ W j
    · exact (he j i i.val i.property (hwu j hj) (hc i)).mono (fun _ hz _ => hz)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hwc j).isOpen_compl.mem_nhds hj)]
        with z hz using fun h' => (hz h').elim
  obtain ⟨j,hjs,hj⟩ := mem_iUnion₂.mp (hs i.property)
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hj)]
    with z hz hzj
  have hz' : C z := ⟨j,hjs,hzj⟩
  unfold f
  rw [dite_eq_left hz']
  exact hz _ hz'.choose_spec.1 hz'.choose_spec.2

end Brunnian.Branched
