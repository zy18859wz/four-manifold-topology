module

public import Brunnian.Background.Orientation
public import Brunnian.Background.AffineSigns

/-!
# Testing volume forms on an open four-dimensional chart

The differential of a chart from an open subset of a four-plane gives a
continuous frame on its image. Evaluation on this one frame detects every
ambient alternating four-form nonzero on the velocity space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SurgeryOrientation
open Set Function Filter Topology Disks

abbrev Form := AlternatingMap ℝ V ℝ (Fin 4)
abbrev Vectors := Fin 4 → V

/-- A frame on an open part of a four-manifold, with a dual form and the
property that a form nonzero on tangent vectors is nonzero on the frame. -/
structure Frame (Y U : Region) where
  field : V → Vectors
  cont : ∀ i, ContinuousOn (fun x => field x i) U
  tangent : ∀ x ∈ U, ∀ i, Velocity Y x (field x i)
  dual : ∀ x ∈ U, ∃ a : Form, a (field x) = 1
  detects : ∀ x ∈ U, ∀ a : Form, ∀ v : Vectors,
    (∀ i, Velocity Y x (v i)) → a v ≠ 0 → a (field x) ≠ 0

variable {X Y U W : Region} {x z w : V} {f g : V → V}

theorem velocity_mono (h : X ⊆ Y) (v : Velocity X x w) : Velocity Y x w := by
  obtain ⟨γ,e,d,m⟩ := v
  exact ⟨γ,e,d,m.mono fun _ t => h t⟩

def includeFour : (Fin 4 → ℝ) →ₗ[ℝ] V where
  toFun v i := if h : i.val < 4 then v ⟨i.val,h⟩ else 0
  map_add' a b := by funext i; by_cases h : i.val < 4 <;> simp [h]
  map_smul' c a := by funext i; by_cases h : i.val < 4 <;> simp [h]

theorem include_axis (i : Fin 4) :
    includeFour (Pi.basisFun ℝ (Fin 4) i) = axis i := by
  funext j
  by_cases h : j.val < 4
  · simp [includeFour, h, Pi.basisFun_apply, Pi.single_apply, axis, Fin.ext_iff]
  · simp [includeFour, h, axis, show j.val ≠ i.val by omega]

theorem four_projection (hx : x ∈ plane 4) :
    includeFour (firstCoordinates (n := 4) (by decide) x) = x := by
  funext i
  by_cases h : i.val < 4
  · simp [includeFour,firstCoordinates,h]
  · simp [includeFour,h,hx i (by omega)]

theorem tangent_plane (d : Velocity (plane 4) z w) :
    includeFour (firstCoordinates (n := 4) (by decide) w) = w := by
  obtain ⟨γ,_,h,m⟩ := d
  let A := (includeFour.comp (firstCoordinates (n := 4) (by decide))).toContinuousLinearMap
  exact (A.hasFDerivAt.comp_hasDerivAt 0 h).unique
    (h.congr_of_eventuallyEq (m.mono fun _ a => four_projection a))

theorem axis_velocity (hw : IsOpen W) (hz : z ∈ plane 4 ∩ W) (i : Fin 4) :
    Velocity (plane 4 ∩ W) z (axis i) := by
  let c (t : ℝ) := z + t • axis i
  have e : c 0 = z := by simp [c]
  have d : HasDerivAt c (axis i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add z)
  refine ⟨c,e,d,?_⟩
  filter_upwards [d.continuousAt.preimage_mem_nhds (hw.mem_nhds (e ▸ hz.2))] with t ht
  refine ⟨fun j hj => ?_,ht⟩
  simp [c,axis,hz.1 j hj,show j.val ≠ i.val by omega]

theorem differential_inverse {A B : V →L[ℝ] V}
    (a : DifferentialAt f X z A) (b : DifferentialAt g Y (f z) B)
    (m : MapsTo f X Y) (l : LeftInvOn g f X) (h : Velocity X z w) :
    Velocity Y (f z) (A w) ∧ B (A w) = w := by
  obtain ⟨γ,e,d,t⟩ := h
  have eg : (f ∘ γ) 0 = f z := congrArg f e
  have dg := a γ e d t
  have tm : ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ γ) t ∈ Y := t.mono fun _ r => m r
  exact ⟨⟨_,eg,dg,tm⟩,(b _ eg dg tm).unique
    (d.congr_of_eventuallyEq (t.mono fun _ r => l r))⟩

theorem detects_axis (a : Form) (A : V →L[ℝ] V) (v : Vectors)
    (h : ∀ j, ∃ t, Velocity (plane 4) z t ∧ A t = v j) (hn : a v ≠ 0) :
    a (fun i : Fin 4 => A (axis i)) ≠ 0 := by
  choose t ht et using h
  let b := a.compLinearMap (A.toLinearMap.comp includeFour)
  have hb : b ≠ 0 := by
    intro k
    apply hn
    let u (j : Fin 4) := firstCoordinates (n := 4) (by decide) (t j)
    have eq : (fun j => A (includeFour (u j))) = v :=
      funext fun j => (congrArg A (tangent_plane (ht j))).trans (et j)
    rw [← eq]
    change b u = 0
    rw [k]
    rfl
  have h' := (AlternatingMap.map_basis_ne_zero_iff (Pi.basisFun ℝ (Fin 4)) b).mpr hb
  change a (fun i : Fin 4 => A (includeFour (Pi.basisFun ℝ (Fin 4) i))) ≠ 0 at h'
  simpa only [include_axis] using h'

theorem frame_of_chart (hw : IsOpen W) (hu : IsOpen U)
    (d : IsDiff f (plane 4 ∩ W) (Y ∩ U)) : Nonempty (Frame Y (Y ∩ U)) := by
  obtain ⟨g,hg,hl,hr⟩ := d.inverse_exists
  obtain ⟨A,ca,da⟩ := d.smooth.differential
  obtain ⟨B,_,db⟩ := hg.smooth.differential
  have inv (x : V) (hx : x ∈ Y ∩ U) (i : Fin 4) :
      Velocity Y x (A (g x) (axis i)) ∧ B x (A (g x) (axis i)) = axis i := by
    have em := hg.maps hx
    have h := differential_inverse (da _ em) (db _ (d.maps em))
      d.maps hl (axis_velocity hw em i)
    rw [hr hx] at h
    exact ⟨velocity_mono inter_subset_left h.1,h.2⟩
  refine ⟨⟨fun x i => A (g x) (axis i),?_,fun x hx i => (inv x hx i).1,?_,?_⟩⟩
  · exact fun i => (ca.comp hg.smooth.continuousOn hg.maps).clm_apply continuousOn_const
  · intro x hx
    refine ⟨(planeVolume (n := 4) (by decide)).compLinearMap (B x).toLinearMap,?_⟩
    change planeVolume (n := 4) (by decide) (fun i => B x (A (g x) (axis i))) = 1
    rw [funext fun i => (inv x hx i).2,volume_axis]
  · intro x hx a v hv nz
    refine detects_axis (z := g x) a (A (g x)) v ?_ nz
    intro j
    have h : Velocity Y (f (g x)) (v j) := by rw [hr hx]; exact hv j
    have d' : IsDiff f ((plane 4 ∩ W) ∩ univ) (Y ∩ U) := by rw [inter_univ]; exact d
    obtain ⟨t,ht,et⟩ := (da _ (hg.maps hx)).lift ⟨hg.maps hx,mem_univ _⟩ d' hu h
    exact ⟨t,velocity_mono inter_subset_left ht,et⟩

end Brunnian.SurgeryOrientation
