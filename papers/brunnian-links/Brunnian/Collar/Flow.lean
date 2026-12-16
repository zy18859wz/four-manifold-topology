module

public import Brunnian.Collar.Compression
public import Brunnian.Partner.Basic

/-!
# The collar homotopy on the whole manifold and on its interior

The same homotopy works on both spaces. It yields a concrete homotopy
equivalence by inclusion, even when the manifold is noncompact.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function ContinuousMap
open scoped ContDiff

variable {X : Four} (d : SmoothCollar X) (p : Profile) {x : V}

def flow (t : ℝ) (x : V) := d.push x (p.path t (d.ht x))

theorem flow_start (x : V) : d.flow p 0 x = x := by simp [flow,Profile.path,push_same]

theorem flow_end (x : V) : d.flow p 1 x = d.core p x := by simp [flow,Profile.path,core]

theorem flow_in (t : ℝ) (ht : t ∈ Times) : MapsTo (d.flow p t) X.pts X.pts := by
  intro z hz
  by_cases h : z ∈ d.strip
  · exact d.sub (d.push_mem h (p.path_maps ht (d.coords h).1))
  rw [flow,d.push_off h]
  exact hz

theorem flow_interior (t : ℝ) (ht : t ∈ Times) :
    MapsTo (d.flow p t) (int4 X.pts) (int4 X.pts) := by
  intro z hz
  by_cases h : z ∈ d.strip
  · have a := p.path_maps ht (d.coords h).1
    apply (d.interior_iff (d.push_mem h a)).mpr
    rw [(d.push_coords h a).1]
    exact p.path_pos ht (d.coords h).1 ((d.interior_iff h).mp hz)
  rw [flow,d.push_off h]
  exact hz

theorem flow_smooth : SmoothOn (fun z : ℝ × V => d.flow p z.1 z.2) (TrackSpace X.pts) := by
  have m : SmoothOn Prod.snd (TrackSpace X.pts) := .of_contDiff contDiff_snd
  have v := Bing.smooth_pair (SmoothOn.of_contDiff (show ContDiff ℝ ∞
    (Prod.fst : ℝ × V → ℝ) from contDiff_fst)) (d.smooth_height m)
  exact d.smooth_push m (fun _ h => h.2)
    ((SmoothOn.of_contDiff p.path_smooth).comp v (mapsTo_univ _ _))
    (fun _ h => p.path_maps h.1.1 (d.coords h.2).1) (fun _ _ he => p.path_top _ he)

theorem homotopy {Z : Region} (s : Z ⊆ X.pts) (m : ∀ t ∈ Times, MapsTo (d.flow p t) Z Z)
    (f : C(Z,Z)) (e : ∀ x, (f x).val = d.core p x.val) :
    f.Homotopic (ContinuousMap.id Z) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun w => ⟨d.flow p w.1.val w.2.val,m _ w.1.property w.2.property⟩,
    ?_⟩,fun x => Subtype.ext (d.flow_start p _),
    fun x => Subtype.ext ((d.flow_end p _).trans (e x).symm)⟩⟩
  exact Continuous.subtype_mk ((d.flow_smooth p).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun w => ⟨w.1.property,s w.2.property⟩)) _

theorem core_homotopic : (Partner.emb_region (d.embedding p)).map.Homotopic
    (ContinuousMap.id X.pts) := d.homotopy p Subset.rfl (d.flow_in p) _ (fun _ => rfl)

def equivalence : ↥(int4 X.pts) ≃ₕ X.pts where
  toFun := (IsEmb.incl inside_subset).map
  invFun := (d.embedding p).map
  left_inv := d.homotopy p inside_subset (d.flow_interior p) _ (fun _ => rfl)
  right_inv := d.homotopy p Subset.rfl (d.flow_in p) _ (fun _ => rfl)

include d in
theorem path_connected : PathConnectedSpace ↥(int4 X.pts) := by
  obtain ⟨p,_⟩ := Profile.exists_small zero_lt_one le_rfl
  let e := d.equivalence p
  obtain ⟨h⟩ := e.left_inv
  have j (x : ↥(int4 X.pts)) : Joined (e.symm (e x)) x := ⟨h.evalAt x⟩
  exact ⟨⟨e.symm X.base⟩,fun x y => (j x).symm.trans
    (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans (j y))⟩

end Brunnian.SmoothCollar
