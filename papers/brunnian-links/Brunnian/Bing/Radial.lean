module

public import Brunnian.Bing.Parameters
public import Brunnian.Geometry.Isotopy

/-!
# The radial spanning balls

A single parametrization crosses the interface of the round handle and
cap smoothly. The free three coordinates are rescaled by q. The normal
radius is recovered from the equation of the sphere.
-/

@[expose] public section
noncomputable section

namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

/-- The copy at signed distance t on the given diameter. -/
def sheet (θ t : ℝ) : V → V := Round.k ∘ ray θ t

theorem sheet_emb {t : ℝ} (ht : t^2 ≤ 1) (θ : ℝ) : IsEmb (sheet θ t) belt (sphere 4) := by
  have e : IsEmb (ray θ t) belt cap :=
    ⟨fun _ hx => ray_cap hx ht θ, .of_contDiff (by apply smooth_code <;> fun_prop),
      shadow, fun _ hx => shadow_ray hx _ _, .of_contDiff smooth_shadow⟩
  exact Round.k_emb.comp e

namespace Parameters

variable (P : Parameters)

def volume (θ s : ℝ) : Region := {y ∈ meridianSphere θ | P.r ≤ s * along θ y}

def depth (x : V) : ℝ := 1 - P.q^2 * r3 x

def radial (θ s : ℝ) (x : V) : V :=
  pt (s * √(P.depth x) * cos θ) (s * √(P.depth x) * sin θ)
    (P.q * x 0) (P.q * x 1) (P.q * x 2)

def project (y : V) : V := pt (y 2 / P.q) (y 3 / P.q) (y 4 / P.q) 0 0

variable {x y : V} {s : ℝ}

theorem depth_bound (hx : x ∈ disk 3) : P.r ^2 ≤ P.depth x := by
  have h : r3 x ≤ 1 := hx.2
  unfold depth
  nlinarith [P.q_sq,sq_nonneg P.q]

theorem depth_pos (hx : x ∈ disk 3) : 0 < P.depth x :=
  lt_of_lt_of_le (pow_pos P.r_pos _) (P.depth_bound hx)

theorem smooth_radial (θ s : ℝ) : SmoothOn (P.radial θ s) (disk 3) := by
  have hd : ContDiff ℝ ∞ P.depth := by unfold depth r3; simp only [sq3]; fun_prop
  have hs := (Round.smooth_root hd (X := disk 3) (fun _ h => P.depth_pos h)).1
  let g := fun z : ℝ × V => pt (s*z.1*cos θ) (s*z.1*sin θ)
    (P.q*z.2 0) (P.q*z.2 1) (P.q*z.2 2)
  have hg : ContDiff ℝ ∞ g := by apply smooth_code <;> fun_prop
  exact smooth_eval hg (smooth_pair hs (SmoothOn.id _))

theorem along_radial (θ s : ℝ) (x : V) :
    along θ (P.radial θ s x) = s * √(P.depth x) :=
  along_ray θ _ (pt 0 0 (P.q*x 0) (P.q*x 1) (P.q*x 2))

theorem radial_maps (θ : ℝ) (hs : s^2 = 1) :
    MapsTo (P.radial θ s) (disk 3) (P.volume θ s) := by
  intro x hx
  refine ⟨⟨⟨pt_plane _ _ _ _ _,?_⟩,?_⟩,?_⟩
  · change squareSum 0 5 (P.radial θ s x) = 1
    rw [radial,sq5,mul_pow,mul_pow (s * _),← mul_add,cos_sq_add_sin_sq,
      mul_pow s,hs,Real.sq_sqrt (P.depth_pos hx).le,depth,r3,sq3]
    ring
  · exact across_ray θ (s * √(P.depth x)) (pt 0 0 (P.q*x 0) (P.q*x 1) (P.q*x 2))
  · rw [along_radial,sign_cancel hs]
    exact (sq_le_sq₀ P.r_pos.le (Real.sqrt_nonneg _)).mp
      ((P.depth_bound hx).trans (Real.sq_sqrt (P.depth_pos hx).le).ge)

theorem project_radial (θ s : ℝ) (hx : x ∈ disk 3) :
    P.project (P.radial θ s x) = x := by
  change pt (P.q*x 0/P.q) (P.q*x 1/P.q) (P.q*x 2/P.q) 0 0 = x
  simp only [mul_div_cancel_left₀ _ P.q_pos.ne']
  exact unpack3 hx.1

theorem project_norm (y : V) : P.q^2 * r3 (P.project y) = Round.v y := by
  have hn := P.q_pos.ne'
  rw [r3,sq3,Round.v,squareSum25]
  change P.q^2 * ((y 2 / P.q)^2 + (y 3 / P.q)^2 + (y 4 / P.q)^2) = _
  field_simp

theorem depth_project {θ : ℝ} (hy : y ∈ meridianSphere θ) :
    P.depth (P.project y) = along θ y ^2 := by
  rw [depth,project_norm,← u_of_flat hy]
  linarith [Round.sum hy.1]

theorem project_maps (θ : ℝ) (hs : s^2 = 1) :
    MapsTo P.project (P.volume θ s) (disk 3) := by
  intro y hy
  have e : P.r^2 ≤ along θ y ^2 := by
    have h := (sq_le_sq₀ P.r_pos.le (P.r_pos.le.trans hy.2)).mpr hy.2
    rwa [mul_pow,hs,one_mul] at h
  have t := P.depth_project hy.1
  unfold depth at t
  refine ⟨?_,?_⟩
  · intro j hj
    unfold project pt
    split_ifs <;> first | rfl | omega
  · change r3 (P.project y) ≤ 1
    apply le_of_mul_le_mul_left _ (pow_pos P.q_pos 2)
    linarith [P.q_sq]

theorem radial_project {θ : ℝ} (hs : s^2 = 1) (hy : y ∈ P.volume θ s) :
    P.radial θ s (P.project y) = y := by
  have t : √(P.depth (P.project y)) = s * along θ y := by
    rw [P.depth_project hy.1,← Real.sqrt_sq (P.r_pos.le.trans hy.2),mul_pow,hs,one_mul]
  rw [radial,t,sign_cancel hs,← x_of_flat hy.1.2,← y_of_flat hy.1.2]
  change pt (y 0) (y 1) (P.q*(y 2/P.q)) (P.q*(y 3/P.q)) (P.q*(y 4/P.q)) = _
  simp only [mul_div_cancel₀ _ P.q_pos.ne']
  exact Stereo.unpack hy.1.1.1

theorem radial_diff (θ : ℝ) (hs : s^2 = 1) :
    IsDiff (P.radial θ s) (disk 3) (P.volume θ s) := by
  have smooth : ContDiff ℝ ∞ P.project := by apply smooth_code <;> fun_prop
  exact ⟨⟨P.radial_maps θ hs,P.smooth_radial _ _,P.project,
    fun _ hx => P.project_radial _ _ hx,.of_contDiff smooth⟩,
    fun y hy => ⟨P.project y,P.project_maps θ hs hy,P.radial_project hs hy⟩⟩

theorem radial_boundary (θ : ℝ) (hs : s^2 = 1) :
    P.radial θ s '' sphere 2 = sheet θ (s*P.a) '' belt := by
  have he : EqOn (P.radial θ s) (sheet θ (s*P.a) ∘ Stereo.span) (sphere 2) := by
    intro x hx
    have h : P.depth x = P.r^2 := by
      rw [depth,show r3 x = 1 from hx.2,P.q_sq]; ring
    rw [comp_apply,sheet,comp_apply,k_ray_eq P hs,span_boundary hx,
      radial,h,Real.sqrt_sq P.r_pos.le]
    rfl
  rw [image_congr he,image_comp,Stereo.span_image]

theorem at_sheet (θ : ℝ) (hs : s^2 = 1) :
    P.radial θ s '' sphere 2 =
      {y ∈ meridianSphere θ | s * along θ y = P.r} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(P.radial_maps θ hs (sphere_disk_subset 2 hx)).1,?_⟩
    have h : P.depth x = P.r^2 := by
      rw [depth,show r3 x = 1 from hx.2,P.q_sq]; ring
    rw [along_radial,sign_cancel hs,h,Real.sqrt_sq P.r_pos.le]
  · rintro ⟨hy,he⟩
    have hv : y ∈ P.volume θ s := ⟨hy,le_of_eq he.symm⟩
    refine ⟨P.project y,⟨(P.project_maps θ hs hv).1,?_⟩,P.radial_project hs hv⟩
    have h := congrArg (fun x : ℝ => x^2) he
    rw [mul_pow,hs,one_mul,← P.depth_project hy,depth] at h
    change r3 (P.project y) = 1
    apply mul_left_cancel₀ (pow_ne_zero 2 P.q_pos.ne')
    linarith [P.q_sq]

theorem opposite_volumes (θ : ℝ) : Disjoint (P.volume θ 1) (P.volume θ (-1)) := by
  apply disjoint_left.mpr
  intro y hy hz
  linarith [hy.2,hz.2,P.r_pos]

theorem separated {i j : Fin 2} (h : i ≠ j) (s : ℝ) :
    Disjoint (P.volume (P.θ i) s) (meridianSphere (P.θ j)) := by
  apply disjoint_left.mpr
  intro y hy hz
  have ht := hy.2
  rw [P.meet h hy.1.2 hz.2,mul_zero] at ht
  exact P.r_pos.not_ge ht

end Parameters
end Brunnian.Bing
