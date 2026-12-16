module

public import Brunnian.Bing.Disks

/-!
# The embedded product one-handle and its two attaching faces

The bar has coordinates D² × [−1,1], with a different point of the
diameter for each value of the third coordinate. The core coordinate
is the selected embedded disk on S². A sign is used for both faces so
that the two attachment calculations are identical.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

def panel (t : ℝ) (x : V) := pt (x 0) (x 1) t 0 0
def foot (x : V) := pt (x 0) (x 1) 0 0 0

def swept (D : Region) : Region := {y | ∃ t ∈ Icc (-1:ℝ) 1, ∃ x ∈ D, panel t x = y}
def bar : Region := swept (disk 2)
def lateral : Region := swept (sphere 1)

theorem compact_bar : IsCompact bar := by
  let f := fun z : ℝ × V => panel z.1 z.2
  have hf : ContDiff ℝ ∞ f := by apply smooth_code <;> fun_prop
  have e : bar = f '' (Icc (-1:ℝ) 1 ×ˢ disk 2) := by
    ext x
    constructor
    · rintro ⟨t,ht,p,hp,rfl⟩
      exact ⟨(t,p),⟨ht,hp⟩,rfl⟩
    · rintro ⟨⟨t,p⟩,⟨ht,hp⟩,rfl⟩
      exact ⟨t,ht,p,hp,rfl⟩
  rw [e]
  exact (isCompact_Icc.prod (compact_disk 2)).image hf.continuous

theorem foot_panel (t : ℝ) {x : V} (hx : x ∈ disk 2) : foot (panel t x) = x :=
  unpack2 hx.1

theorem foot_maps : MapsTo foot bar (disk 2) := by
  rintro _ ⟨t,_,x,hx,rfl⟩
  rw [foot_panel t hx]
  exact hx

theorem smooth_panel : ContDiff ℝ ∞ (fun z : ℝ × V => panel z.1 z.2) := by
  apply smooth_code <;> fun_prop

theorem smooth_foot : ContDiff ℝ ∞ foot := by apply smooth_code <;> fun_prop

theorem sign_range {s : ℝ} (hs : s^2 = 1) : s ∈ Icc (-1:ℝ) 1 :=
  abs_le.mp (norm_sign hs).le

theorem panel_maps {s : ℝ} (hs : s^2 = 1) : MapsTo (panel s) (disk 2) bar :=
  fun x hx => ⟨s,sign_range hs,x,hx,rfl⟩

theorem panel_emb {s : ℝ} (hs : s^2 = 1) : IsEmb (panel s) (disk 2) bar :=
  ⟨panel_maps hs,.of_contDiff (by apply smooth_code <;> fun_prop),foot,fun _ hx => foot_panel s hx,
    .of_contDiff smooth_foot⟩

theorem lateral_sub : lateral ⊆ bar := by
  rintro _ ⟨t,ht,x,hx,rfl⟩
  exact ⟨t,ht,x,sphere_disk_subset 1 hx,rfl⟩

namespace Parameters

variable (P : Parameters) (θ : ℝ) {δ : V → V}

theorem small {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : (P.a*t)^2 < 1 := by
  have hs : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [mul_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) hs) P.a_sq

def strip (δ : V → V) (x : V) := ray θ (P.a*x 2) (δ (foot x))

def bridge (δ : V → V) := Round.k ∘ P.strip θ δ

theorem strip_panel (δ : V → V) (t : ℝ) {x : V} (hx : x ∈ disk 2) :
    P.strip θ δ (panel t x) = ray θ (P.a*t) (δ x) := by
  rw [strip,foot_panel _ hx]; rfl

theorem bridge_panel (δ : V → V) (t : ℝ) {x : V} (hx : x ∈ disk 2) :
    P.bridge θ δ (panel t x) = sheet θ (P.a*t) (δ x) :=
  congrArg Round.k (P.strip_panel θ δ t hx)

theorem strip_low (x : V) : along θ (P.strip θ δ x) = P.a*x 2 := along_ray _ _ _

theorem strip_high (hδ : IsEmb δ (disk 2) belt) {x : V} (hx : x ∈ bar) :
    shadow (P.strip θ δ x) = δ (foot x) := shadow_ray (hδ.maps (foot_maps hx)) _ _

theorem strip_caps (hδ : IsEmb δ (disk 2) belt) : MapsTo (P.strip θ δ) bar cap := by
  rintro _ ⟨t,ht,x,hx,rfl⟩
  rw [P.strip_panel θ δ t hx]
  exact ray_cap (hδ.maps hx) (P.small ht).le θ

theorem strip_emb (hδ : IsEmb δ (disk 2) belt) : IsEmb (P.strip θ δ) bar cap := by
  obtain ⟨g,hl,sg⟩ := hδ.inverse
  let k := fun y : V => panel (along θ y / P.a) (g (shadow y))
  have smooth : SmoothOn (P.strip θ δ) bar := by
    have a : ContDiff ℝ ∞ (fun x : V => P.a*x 2) := by fun_prop
    exact smooth_eval (smooth_ray θ) (smooth_pair (.of_contDiff a)
      (hδ.smooth.comp (.of_contDiff smooth_foot) foot_maps))
  refine ⟨P.strip_caps θ hδ,smooth,k,?_,?_⟩
  · rintro _ ⟨t,ht,x,hx,rfl⟩
    unfold k
    rw [P.strip_panel θ δ t hx,along_ray,mul_div_cancel_left₀ _ P.a_pos.ne',
      shadow_ray (hδ.maps hx),hl hx]
  · have maps : MapsTo shadow (P.strip θ δ '' bar) (δ '' disk 2) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,foot_maps hx,(P.strip_high θ hδ hx).symm⟩
    have sc : ContDiff ℝ ∞ (fun x : V => along θ x / P.a) := (smooth_along θ).div_const _
    exact smooth_eval smooth_panel (smooth_pair (.of_contDiff sc)
      (sg.comp (.of_contDiff smooth_shadow) maps))

theorem bridge_emb (hδ : IsEmb δ (disk 2) belt) :
    IsEmb (P.bridge θ δ) bar (meridianSphere θ) := by
  have h := Round.k_emb.comp (P.strip_emb θ hδ)
  apply h.restrict Subset.rfl
  intro x hx
  exact ⟨h.maps hx,by rw [comp_apply,across_k,strip,across_ray,mul_zero]⟩

theorem strip_u {x : V} (hx : x ∈ bar) : Round.u (P.strip θ δ x) < 1 := by
  obtain ⟨t,ht,p,hp,rfl⟩ := hx
  rw [strip_panel P θ δ t hp,u_ray]
  exact P.small ht

theorem bridge_at (δ : V → V) (t : ℝ) {x : V} (hx : x ∈ disk 2) :
    along θ (P.bridge θ δ (panel t x)) = P.r*t := by
  rw [P.bridge_panel θ δ t hx,sheet,comp_apply,along_k,along_ray,r]; ring

theorem face_eq (δ : V → V) (s : ℝ) : EqOn (P.bridge θ δ ∘ panel s)
    (sheet θ (s*P.a) ∘ δ) (disk 2) := by
  intro x hx
  rw [comp_apply,P.bridge_panel θ δ s hx,mul_comm P.a s]
  rfl

theorem face_sub (hδ : IsEmb δ (disk 2) belt) {s : ℝ} (hs : s^2 = 1) :
    (P.bridge θ δ ∘ panel s) '' disk 2 ⊆ P.radial θ s '' sphere 2 := by
  rw [image_congr (P.face_eq θ δ s),image_comp,P.radial_boundary θ hs]
  exact image_mono hδ.maps.image_subset

theorem face_inter (hδ : IsEmb δ (disk 2) belt) {s : ℝ} (hs : s^2 = 1) :
    P.bridge θ δ '' bar ∩ P.volume θ s = (P.bridge θ δ ∘ panel s) '' disk 2 := by
  ext y
  constructor
  · rintro ⟨⟨_,⟨t,ht,x,hx,rfl⟩,rfl⟩,hy⟩
    have h := hy.2
    rw [P.bridge_at θ δ t hx, mul_left_comm] at h
    have he : s*t = 1 := by
      have hl : 1 ≤ s*t := le_of_mul_le_mul_left (by rw [mul_one]; exact h) P.r_pos
      have hu : (s*t)^2 ≤ 1 := by rw [mul_pow,hs]; nlinarith [ht.1,ht.2]
      nlinarith
    have e : t = s := by rw [← sign_cancel hs t,he,mul_one]
    exact ⟨x,hx,by rw [e];rfl⟩
  · intro hy
    refine ⟨?_,
      (P.radial_diff θ hs).maps.image_subset (image_mono (sphere_disk_subset 2)
        (P.face_sub θ hδ hs hy))⟩
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨panel s x,panel_maps hs hx,rfl⟩

theorem bridge_disjoint (D : Disks) {i j : Fin 2} (h : i ≠ j) :
    Disjoint (P.bridge (P.θ i) (D.δ i) '' bar) (P.bridge (P.θ j) (D.δ j) '' bar) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have he := Round.k_emb.inj (P.strip_caps _ (D.chart j) hy) (P.strip_caps _ (D.chart i) hx) e
  have q := congrArg shadow he
  rw [P.strip_high _ (D.chart j) hy,P.strip_high _ (D.chart i) hx] at q
  exact disjoint_left.mp (D.apart h) ⟨_,foot_maps hx,rfl⟩ ⟨_,foot_maps hy,q⟩

end Parameters
end Brunnian.Bing
