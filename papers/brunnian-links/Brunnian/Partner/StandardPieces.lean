module

public import Brunnian.Partner.DiskEdges
public import Brunnian.Units.Round

/-!
# The compact standard pieces and their common boundary

The two maps of the spherical product decomposition send the handle and cap
to opposite closed inequalities. Their boundary equations hold in the
intrinsic smooth chart definition. A transverse path from the other side
rules out every point of the common face being interior.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Topology KnotUnits Round

variable {x : V}

theorem compact_handle : IsCompact handle := by
  have hw : IsCompact wide := (Relative.compact_sphere 4).inter_right
    (isClosed_le continuous_const smooth_u.continuous)
  obtain ⟨g,hg,_⟩ := h_diff.inverse_exists
  rw [← hg.image]
  exact hw.image_of_continuousOn hg.smooth.continuousOn

theorem compact_cap : IsCompact cap := by
  have hw : IsCompact thin := (Relative.compact_sphere 4).inter_right
    (isClosed_le smooth_u.continuous continuous_const)
  obtain ⟨g,hg,_⟩ := k_diff.inverse_exists
  rw [← hg.image]
  exact hw.image_of_continuousOn hg.smooth.continuousOn

namespace Partner

theorem path_edge {A D : Region} {g : V → V}
    (sphereIn : int4 (sphere 4) = sphere 4) (d : IsDiff g A D)
    (hd : D ⊆ sphere 4) (hx : x ∈ A)
    (p : ℝ → V) (hc : Continuous p) (e : p 1 = g x)
    (h : ∀ t : ℝ, 0 < t → t < 1 → p t ∈ sphere 4 \ D) : x ∈ bd4 A := by
  refine ⟨hx,fun hi => ?_⟩
  have h₁ := (d.image_inside 4).le (mem_image_of_mem _ hi)
  have h₂ : g x ∈ int4 (sphere 4) := sphereIn.ge (hd (d.maps hx))
  obtain ⟨U,hu,hxU,_,sub⟩ := chart_neighborhood hd h₁ h₂.2 Subset.rfl
  have hm : p ⁻¹' U ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (hu.mem_nhds (by rw [e]; exact hxU))
  obtain ⟨a,b,hab,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt zero_lt_one hab.1)
  have ht₀ := h t (lt_of_le_of_lt (le_max_left _ _) ht) ht'
  exact ht₀.2 (sub ⟨ht₀.1,hI ⟨lt_of_le_of_lt (le_max_right _ _) ht,ht'.trans hab.2⟩⟩).1

theorem moving_scale (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (x : V) :
    Continuous (fun t => scale (a t) (b t) x) := by
  apply continuous_pi
  intro i
  unfold scale
  split_ifs <;> fun_prop

theorem scale_one (x : V) : scale 1 1 x = x := by
  funext i
  simp [scale]

theorem cont_h : Continuous h := by
  have hv := smooth_v.continuous
  apply continuous_pi
  intro i
  unfold h scale
  split_ifs <;> fun_prop

theorem cont_k : Continuous k := by
  have hu := smooth_u.continuous
  apply continuous_pi
  intro i
  unfold k scale
  split_ifs <;> fun_prop

theorem seam_handle (sphereIn : int4 (sphere 4) = sphere 4) (hx : x ∈ seam) :
    x ∈ bd4 handle := by
  have hu : u x = 1 := hx.2.1
  have hv : v x = 1 := hx.2.2
  apply path_edge sphereIn h_diff (fun _ h => h.1) (seam_subset_handle hx)
    (fun t => k (scale t 1 x))
    (cont_k.comp (moving_scale id (fun _ => 1) continuous_id continuous_const x))
    (by rw [scale_one,seam_agree hx])
  intro t ht ht'
  have h : scale t 1 x ∈ cap := by
    refine ⟨scale_plane _ _ hx.1,?_,?_⟩
    · change u _ ≤ 1
      rw [scale_u,hu]
      nlinarith
    · change v _ = 1
      rw [scale_v,hv]
      norm_num
  refine ⟨(k_maps h).1,fun hn => ?_⟩
  have h₁ := hn.2
  rw [ku,scale_u,hu] at h₁
  nlinarith

theorem seam_cap (sphereIn : int4 (sphere 4) = sphere 4) (hx : x ∈ seam) :
    x ∈ bd4 cap := by
  have hu : u x = 1 := hx.2.1
  have hv : v x = 1 := hx.2.2
  apply path_edge sphereIn k_diff (fun _ h => h.1) (seam_subset_cap hx)
    (fun t => h (scale 1 t x))
    (cont_h.comp (moving_scale (fun _ => 1) id continuous_const continuous_id x))
    (by rw [scale_one,seam_agree hx])
  intro t ht ht'
  have a : scale 1 t x ∈ handle := by
    refine ⟨scale_plane _ _ hx.1,?_,?_⟩
    · change u _ = 1
      rw [scale_u,hu]
      norm_num
    · change v _ ≤ 1
      rw [scale_v,hv]
      nlinarith
  refine ⟨(h_maps a).1,fun hn => ?_⟩
  have h₁ := hn.2
  rw [Round.hu a,scale_v,hv] at h₁
  nlinarith

theorem strict_wide (sphereIn : int4 (sphere 4) = sphere 4)
    (hx : x ∈ sphere 4) (ht : 16/25 < u x) : x ∈ int4 wide := by
  apply inside_of_agree (sphereIn.ge hx)
    (isOpen_lt (continuous_const (y := (16/25 : ℝ))) smooth_u.continuous) ht
  ext y
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,le_of_lt h.2⟩,h.2⟩⟩

theorem strict_thin (sphereIn : int4 (sphere 4) = sphere 4)
    (hx : x ∈ sphere 4) (ht : u x < 16/25) : x ∈ int4 thin := by
  apply inside_of_agree (sphereIn.ge hx)
    (isOpen_lt smooth_u.continuous (continuous_const (y := (16/25 : ℝ)))) ht
  ext y
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,le_of_lt h.2⟩,h.2⟩⟩

end Partner

theorem edge_handle (sphereIn : int4 (sphere 4) = sphere 4) : bd4 handle = seam := by
  apply Subset.antisymm _ (fun _ hx => Partner.seam_handle sphereIn hx)
  intro x hx
  refine ⟨hx.1.1,hx.1.2.1,hx.1.2.2.eq_or_lt.resolve_right ?_⟩
  intro lt
  have t : 16/25 < u (h x) := by
    rw [hu hx.1]
    change v x < 1 at lt
    linarith
  have hn := Partner.strict_wide sphereIn (h_maps hx.1).1 t
  exact hx.2 ⟨hx.1,h_diff.modeledAt hx.1 hn.2⟩

theorem edge_cap (sphereIn : int4 (sphere 4) = sphere 4) : bd4 cap = seam := by
  apply Subset.antisymm _ (fun _ hx => Partner.seam_cap sphereIn hx)
  intro x hx
  refine ⟨hx.1.1,hx.1.2.1.eq_or_lt.resolve_right ?_,hx.1.2.2⟩
  intro lt
  have t : u (k x) < 16/25 := by
    rw [ku]
    change u x < 1 at lt
    linarith
  have hn := Partner.strict_thin sphereIn (k_maps hx.1).1 t
  exact hx.2 ⟨hx.1,k_diff.modeledAt hx.1 hn.2⟩

end Brunnian
