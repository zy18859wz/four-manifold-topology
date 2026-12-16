module

public import Brunnian.Disk.Coordinates

/-!
# Smooth continuation of a product disk at its corner

Work in the ordinary 4-ball. A smooth ambient extension need not carry
the continuation of the disk's rim to the unit sphere. Correct it by
the length of the image over the same unit base direction. The correction
is identically one on the prescribed block. Unique differentiability on
the block then gives local invertibility on the entire 4-plane.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Filter Topology KnotUnits Stereo SphericalCharts Packing Partner Fibers Branched
open scoped ContDiff

variable {x : V} {v g : V → V}

def wall : Region := {x ∈ plane 4 | sndSq x = 1}

def unitBase (x : V) := stretch 1 (√(sndSq x))⁻¹ x

theorem unit_base (hx : x ∈ block) (h : 0 < sndSq x) :
    unitBase x ∈ block ∩ wall := by
  have e : sndSq (unitBase x) = 1 := by
    rw [unitBase,second_stretch,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  refine ⟨block_iff.mpr ⟨stretch_plane _ _ _,?_,e.le⟩,stretch_plane _ _ _,e⟩
  rw [unitBase,first_stretch,one_pow,one_mul]
  exact (block_iff.mp hx).2.1

theorem unit_smooth (h : 0 < sndSq x) : ContDiffAt ℝ ∞ unitBase x :=
  stretch_smooth.contDiffAt.comp x (contDiffAt_const.prodMk
    (((second_sm.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne').prodMk contDiffAt_id))

def divisor (g : V → V) (x : V) :=
  1 + Real.smoothTransition (2*sndSq x - 1) * (squareSum 0 4 (g (unitBase x)) - 1)

theorem size_smooth : ContDiff ℝ ∞ (squareSum 0 4) := by
  rw [show squareSum 0 4 = fun x => fstSq x + sndSq x from funext split4]
  exact first_sm.add second_sm

theorem divisor_sm (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (divisor g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases p : 0 < sndSq x
  · have h : ContDiff ℝ ∞ (fun x => 2*sndSq x - 1) :=
      (contDiff_const.mul second_sm).sub contDiff_const
    exact contDiffAt_const.add (((Real.smoothTransition.contDiff.comp h).contDiffAt).mul
      (((size_smooth.comp hg).contDiffAt.comp x (unit_smooth p)).sub contDiffAt_const))
  have q : sndSq x < 1/2 := by linarith
  apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
  filter_upwards [second_sm.continuous.continuousAt (gt_mem_nhds q)] with y hy
  change sndSq y < 1/2 at hy
  rw [divisor,Real.smoothTransition.zero_of_nonpos (by linarith : 2*sndSq y-1 ≤ 0),
    zero_mul,add_zero]

theorem divisor_eq (h : MapsTo g (block ∩ wall) (sphere 3)) (hx : x ∈ block) :
    divisor g x = 1 := by
  by_cases p : 0 < sndSq x
  · have q : squareSum 0 4 (g (unitBase x)) = 1 := (h (unit_base hx p)).2
    rw [divisor,q,sub_self,mul_zero,add_zero]
  rw [divisor,Real.smoothTransition.zero_of_nonpos (by linarith : 2*sndSq x-1 ≤ 0),
    zero_mul,add_zero]

def adjust (g : V → V) (x : V) := (√(divisor g x))⁻¹ • g x

theorem adjust_sm (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (adjust g) {x | 0 < divisor g x} := by
  intro x h
  change 0 < divisor g x at h
  exact ((((divisor_sm hg).contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne').smul
    hg.contDiffAt).contDiffWithinAt

theorem adjust_wall (hp : ∀ x, g x ∈ plane 4) :
    MapsTo (adjust g) (wall ∩ {x | 0 < divisor g x}) (sphere 3) := by
  rintro x ⟨⟨hx,e⟩,h⟩
  change 0 < divisor g x at h
  have q : divisor g x = squareSum 0 4 (g x) := by
    have f : unitBase x = x := by
      rw [unitBase,e,Real.sqrt_one,inv_one,stretch_one hx]
    rw [divisor,f,e,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2*1-1)]
    ring
  refine ⟨plane_smul (hp x) _,?_⟩
  change squareSum 0 4 ((√(divisor g x))⁻¹ • g x) = 1
  rw [squareSum_smul,inv_pow,Real.sq_sqrt h.le,← q,inv_mul_cancel₀ h.ne']

theorem plane_germ {U : Region} (hu : IsOpen U) (hx : x ∈ block ∩ U)
    (hv : IsEmb v block (plane 4)) (hg : ContDiffOn ℝ ∞ g U)
    (e : EqOn g v block) (p : ∀ z, g z ∈ plane 4) :
    NearDiff g (plane 4) (plane 4) x := by
  let W := selectPlane 4 ⁻¹' U
  have hw : IsOpen W := hu.preimage (selectPlane_smooth 4).continuous
  have hxW : x ∈ W := by unfold W; rw [mem_preimage,selectPlane_eq hx.1.1]; exact hx.2
  have m : x ∈ selectPlane 4 ⁻¹' block := by rw [mem_preimage,selectPlane_eq hx.1.1]; exact hx.1
  have hs := extend_smooth hg 4
  have hi := unit_derivative (padded_emb hv) m (unique_block x m)
    (hs.contDiffAt (hw.mem_nhds hxW)) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Partner.extend,padded,padded,comp_apply,selectPlane_eq (p _),e hy])
  obtain ⟨O,ho,hxO,_,hz,hd⟩ := ambient_inverse hw hxW hs hi
  have a : NearDiff (Partner.extend 4 g) (plane 4) (plane 4) x := by
    refine ⟨O,_,ho,hz,⟨hx.1.1,hxO⟩,hd.toIsEmb.on_image inter_subset_right ?_⟩
    ext z
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨ey ▸ (extend_plane _ _ _).mpr hy.1,⟨y,hy.2,ey⟩⟩,
      fun ⟨hz,y,hy,ey⟩ => ⟨y,⟨(extend_plane _ _ _).mp (ey.symm ▸ hz),hy⟩,ey⟩⟩
  refine a.congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Partner.extend,padded,selectPlane_eq hy,comp_apply,selectPlane_eq (p _),sub_self,add_zero]

/-- Extend an embedding of the whole closed block, retaining the rim. -/
theorem wall_extension (hv : IsEmb v block (disk 4))
    (he : MapsTo v (block ∩ wall) (sphere 3)) :
    ∃ (g : V → V) (U : Region), IsOpen U ∧ block ⊆ U ∧
      EqOn g v block ∧ MapsTo g (wall ∩ U) (sphere 3) ∧
      ∀ x ∈ block, NearDiff g (plane 4) (plane 4) x := by
  obtain ⟨f,hf,q⟩ := ambient_extension (f := v) (A := block) compact_block (by
    intro x hx
    obtain ⟨U,hu,hxU,p,hp,ep⟩ := hv.smooth x hx
    exact ⟨_,hu,hxU,_,hp,ep.symm⟩)
  let g := selectPlane 4 ∘ f
  have hg := (selectPlane_smooth 4).comp hf
  have p : ∀ x, g x ∈ plane 4 := fun _ => selectPlane_mem _ _
  have e : EqOn g v block := by
    intro x hx
    rw [show g x = selectPlane 4 (f x) from rfl,mem_of_mem_nhdsWithin hx (q x hx),
      selectPlane_eq (hv.maps hx).1]
  have a : MapsTo g (block ∩ wall) (sphere 3) := fun x hx => by rw [e hx.1]; exact he hx
  have same : EqOn (adjust g) v block := by
    intro x hx
    rw [adjust,divisor_eq a hx,Real.sqrt_one,inv_one,one_smul,e hx]
  have o : IsOpen {x | 0 < divisor g x} := isOpen_lt continuous_const (divisor_sm hg).continuous
  have s : block ⊆ {x | 0 < divisor g x} :=
    fun x hx => show 0 < divisor g x by rw [divisor_eq a hx]; exact one_pos
  exact ⟨adjust g,_,o,s,same,adjust_wall p,fun x hx => plane_germ o ⟨hx,s hx⟩
    (hv.restrict Subset.rfl (fun _ hy => (hv.maps hy).1)) (adjust_sm hg) same
    (fun z => plane_smul (p z) _)⟩

end Brunnian.Relative.Tube
