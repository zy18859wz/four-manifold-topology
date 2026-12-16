module

public import Brunnian.Rounding.Coordinates
public import Brunnian.Disk.Compact

/-!
# Smooth continuation of a bridge at a closed end panel

Normalize the continuation by the image radius over the same transverse
point on the panel. This maps the continued end plane to the unit sphere.
The derivative argument works at rim points because the closed bar is
convex and full dimensional in its three-plane.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Partner Branched Relative.Fibers Relative.Tube
open scoped ContDiff

variable {x : V} {s : ℝ} {U O : Region} {g v : V → V}

theorem unique_bar (hu : IsOpen U) : UniqueDiffOn ℝ (selectPlane 3 ⁻¹' (bar ∩ U)) := by
  let H := {z : V | fstSq z ≤ 1 ∧ z 2 ∈ Icc (-1:ℝ) 1}
  have e : selectPlane 3 ⁻¹' (bar ∩ U) = H ∩ selectPlane 3 ⁻¹' U := by
    ext z
    rw [preimage_inter,mem_inter_iff,mem_preimage,bar_iff,and_iff_right (selectPlane_mem _ _)]
    rfl
  have c : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    exact ⟨(first_combo a b x y hab ha hb).trans
      ((add_le_add (mul_le_of_le_one_right ha hx.1)
        (mul_le_of_le_one_right hb hy.1)).trans_eq hab),convex_Icc _ _ hx.2 hy.2 ha hb hab⟩
  have n : (interior H).Nonempty := by
    have ho := (isOpen_lt first_sm.continuous (continuous_const (y := (1:ℝ)))).inter
      ((isOpen_Ioo (a := (-1:ℝ)) (b := 1)).preimage (continuous_apply (2 : Fin 10)))
    have sub : {z : V | fstSq z < 1} ∩ {z : V | z 2 ∈ Ioo (-1:ℝ) 1} ⊆ H :=
      fun _ h => ⟨h.1.le,Ioo_subset_Icc_self h.2⟩
    refine ⟨0,interior_maximal sub ho ?_⟩
    simp [fstSq,norm2,first]
  rw [e]
  exact fun z hz => (uniqueDiffOn_convex c n z hz.1).inter
    ((hu.preimage (selectPlane_smooth _).continuous).mem_nhds hz.2)

theorem bar_germ (hu : IsOpen U) (ho : IsOpen O)
    (hx : x ∈ bar ∩ U) (hxo : x ∈ O)
    (hv : IsEmb v (bar ∩ U) (plane 3)) (hg : ContDiffOn ℝ ∞ g O)
    (e : EqOn g v (bar ∩ U)) (p : ∀ z, g z ∈ plane 3) :
    NearDiff g (plane 3) (plane 3) x := by
  have a := (bar_iff.mp hx.1).1
  let W := selectPlane 3 ⁻¹' O
  have hw : IsOpen W := ho.preimage (selectPlane_smooth 3).continuous
  have hxW : x ∈ W := by unfold W; rw [mem_preimage,selectPlane_eq a]; exact hxo
  have m : x ∈ selectPlane 3 ⁻¹' (bar ∩ U) := by rw [mem_preimage,selectPlane_eq a]; exact hx
  have hs := extend_smooth hg 3
  have hi := unit_derivative (padded_emb hv) m (unique_bar hu x m)
    (hs.contDiffAt (hw.mem_nhds hxW)) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Partner.extend,padded,padded,comp_apply,selectPlane_eq (p _),e hy])
  obtain ⟨T,ht,hxT,_,hz,hd⟩ := ambient_inverse hw hxW hs hi
  have k : NearDiff (Partner.extend 3 g) (plane 3) (plane 3) x := by
    refine ⟨T,_,ht,hz,⟨a,hxT⟩,hd.toIsEmb.on_image inter_subset_right ?_⟩
    ext z
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨ey ▸ (extend_plane _ _ _).mpr hy.1,⟨y,hy.2,ey⟩⟩,
      fun ⟨hz,y,hy,ey⟩ => ⟨y,⟨(extend_plane _ _ _).mp (ey.symm ▸ hz),hy⟩,ey⟩⟩
  refine k.congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Partner.extend,padded,selectPlane_eq hy,comp_apply,selectPlane_eq (p _),sub_self,add_zero]

def endPlane (s : ℝ) : Region := {z ∈ plane 3 | z 2 = s}

def factor (s : ℝ) (g : V → V) (x : V) := squareSum 0 3 (g (panel s x))

def correct (s : ℝ) (g : V → V) (x : V) := (√(factor s g x))⁻¹ • g x

theorem length_sm : ContDiff ℝ ∞ (squareSum 0 3) := Relative.smooth_sum _ _

theorem factor_sm (hg : ContDiff ℝ ∞ g) (s : ℝ) : ContDiff ℝ ∞ (factor s g) :=
  length_sm.comp (hg.comp (panel_smooth s))

theorem correct_sm (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    ContDiffOn ℝ ∞ (correct s g) {x | 0 < factor s g x} := by
  intro x h
  change 0 < factor s g x at h
  exact ((((factor_sm hg s).contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne').smul
    hg.contDiffAt).contDiffWithinAt

theorem correct_end (hp : ∀ z, g z ∈ plane 3) :
    MapsTo (correct s g) (endPlane s ∩ {z | 0 < factor s g z}) (sphere 2) := by
  rintro z ⟨⟨hz,e⟩,p⟩
  change 0 < factor s g z at p
  have a : factor s g z = squareSum 0 3 (g z) := by rw [factor,panel_in hz e]
  refine ⟨plane_smul (hp z) _,?_⟩
  change squareSum 0 3 ((√(factor s g z))⁻¹ • g z) = 1
  rw [squareSum_smul,inv_pow,Real.sq_sqrt p.le,← a,inv_mul_cancel₀ p.ne']

theorem factor_one (m : MapsTo g (panel s '' disk 2) (sphere 2)) (hx : x ∈ bar) :
    factor s g x = 1 := by
  have a : panel s x ∈ panel s '' disk 2 :=
    panel_disk.mpr ⟨panel_plane _ _,(bar_iff.mp hx).2.1,rfl⟩
  exact (m a).2

theorem end_extension (hs : s^2 = 1) (hu : IsOpen U) (cu : panel s '' disk 2 ⊆ U)
    (hv : IsEmb v (bar ∩ U) (plane 3)) (m : MapsTo v (panel s '' disk 2) (sphere 2)) :
    ∃ (g : V → V) (O : Region), IsOpen O ∧ panel s '' disk 2 ⊆ O ∧ O ⊆ U ∧
      EqOn g v (bar ∩ O) ∧ MapsTo g (endPlane s ∩ O) (sphere 2) ∧
      ∀ x ∈ panel s '' disk 2, NearDiff g (plane 3) (plane 3) x := by
  have sub : panel s '' disk 2 ⊆ bar ∩ U := subset_inter (panel_subset hs) cu
  obtain ⟨f,hf,q⟩ := ambient_extension (f := v) (A := bar ∩ U) (compact_panel s) (by
    intro x hx
    obtain ⟨W,hw,hxW,p,hp,ep⟩ := hv.smooth x (sub hx)
    exact ⟨_,hw,hxW,_,hp,ep.symm⟩)
  let g := selectPlane 3 ∘ f
  have hg := (selectPlane_smooth 3).comp hf
  have p : ∀ x, g x ∈ plane 3 := fun _ => selectPlane_mem _ _
  obtain ⟨W,hw,cw,r⟩ := near_all q
  have e : EqOn g v (bar ∩ (U ∩ W)) := by
    intro x hx
    rw [show g x = selectPlane 3 (f x) from rfl,r _ ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩,
      selectPlane_eq (hv.maps ⟨hx.1,hx.2.1⟩)]
  have mg : MapsTo g (panel s '' disk 2) (sphere 2) := by
    intro x hx
    rw [e ⟨panel_subset hs hx,cu hx,cw hx⟩]
    exact m hx
  have eq : EqOn (correct s g) v (bar ∩ (U ∩ W)) := by
    intro x hx
    rw [correct,factor_one mg hx.1,Real.sqrt_one,inv_one,one_smul,e hx]
  let L := {z | 0 < factor s g z}
  have hl : IsOpen L := isOpen_lt continuous_const (factor_sm hg s).continuous
  have a : panel s '' disk 2 ⊆ L :=
    fun _ h => (show (0:ℝ) < 1 from one_pos).trans_eq (factor_one mg (panel_subset hs h)).symm
  have i : bar ∩ (U ∩ W) ⊆ bar ∩ U := fun _ h => ⟨h.1,h.2.1⟩
  exact ⟨correct s g,(U ∩ W) ∩ L,(hu.inter hw).inter hl,subset_inter (subset_inter cu cw) a,
    inter_subset_left.trans inter_subset_left,fun _ h => eq ⟨h.1,h.2.1⟩,
    fun _ h => correct_end p ⟨h.1,h.2.2⟩,
    fun _ h => bar_germ (hu.inter hw) hl ⟨panel_subset hs h,cu h,cw h⟩ (a h)
      (hv.restrict i (hv.maps.mono_left i)) (correct_sm hg s) eq (fun _ => plane_smul (p _) _)⟩

end Brunnian.Bing.Bend
