module

public import Brunnian.StandardDisk.Link
public import Brunnian.Geometry.Alexander

/-!
# Alexander's trick relative to an entire collar

A homeomorphism equal to the identity near the boundary can be joined
to the identity while fixing a radial collar at every time.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open StandardSphere (pad pad_embedding)

def collar (r : ℝ) : Set (B 4) := {x | r < ‖x.val‖}

variable {r : ℝ} {x : B 4} {W : Set (B 4)} {a : V → V}

theorem collar_open (r : ℝ) : IsOpen (collar r) :=
  isOpen_lt continuous_const continuous_subtype_val.norm

theorem face_subset_collar (h : r < 1) : face 4 ⊆ collar r := by
  intro x hx
  change x.val ∈ Metric.sphere 0 1 at hx
  rw [Metric.mem_sphere,dist_zero_right] at hx
  change r < ‖x.val‖
  rwa [hx]

theorem exists_collar (ho : IsOpen W) (s : face 4 ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ collar r ⊆ W := by
  by_cases h : Wᶜ.Nonempty
  · obtain ⟨x,hx,hmax⟩ := ho.isClosed_compl.isCompact.exists_isMaxOn h
      continuous_subtype_val.norm.continuousOn
    have le := Metric.mem_closedBall.mp x.property
    rw [dist_zero_right] at le
    have lt : ‖x.val‖ < 1 := lt_of_le_of_ne le fun e => hx (s (by
      change x.val ∈ Metric.sphere 0 1
      rwa [Metric.mem_sphere,dist_zero_right]))
    refine ⟨(1 + ‖x.val‖)/2,by positivity,by linarith,?_⟩
    intro y hy
    by_contra hn
    have a : ‖y.val‖ ≤ ‖x.val‖ := hmax (show y ∈ Wᶜ from hn)
    change (1 + ‖x.val‖)/2 < ‖y.val‖ at hy
    linarith
  · exact ⟨1/2,by norm_num,by norm_num,fun x _ => Classical.byContradiction fun n => h ⟨x,n⟩⟩

theorem scaled_collar (h : x ∈ collar r) {t : ℝ} (ht : t ∈ Times) (hn : t ≠ 0)
    (hs : t⁻¹ • point x ∈ disk 4) : t⁻¹ • point x ∈ point '' collar r := by
  obtain ⟨y,e⟩ := (full (by decide : 4 ≤ 10)).ge hs
  have eq : y.val = t⁻¹ • x.val := by
    apply (pad_embedding (by decide : 4 ≤ 10)).injective
    rw [map_smul]
    exact e
  refine ⟨y,?_,e⟩
  change r < ‖y.val‖
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.1)]
  exact lt_of_lt_of_le h (le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_inv₀ (lt_of_le_of_ne ht.1 (Ne.symm hn))).mpr ht.2))

theorem alexander_fixed (he : EqOn a id (point '' collar r))
    {t : ℝ} (ht : t ∈ Times) {y : V} (hy : y ∈ point '' collar r) :
    Alexander.F a (t,y) = (t,y) := by
  obtain ⟨x,hx,rfl⟩ := hy
  by_cases n : t = 0
  · subst t
    exact Alexander.start _ _
  have e : Alexander.extend a (t⁻¹ • point x) = t⁻¹ • point x := by
    by_cases s : t⁻¹ • point x ∈ disk 4
    · rw [Alexander.extend_in _ s]
      exact he (scaled_collar hx ht n s)
    exact Alexander.extend_out _ s
  rw [Alexander.positive _ n,e,smul_inv_smul₀ n]

theorem collar_motion (ha : TopIso a (disk 4) (disk 4)) (hr : r < 1)
    (he : EqOn a id (point '' collar r)) :
    ∃ J : TopologicalMotion 4, J.Fixes (collar r) ∧
      ∀ x, a (point x) = point (J.atTime 1 x) := by
  obtain ⟨b,hb,hl,hr'⟩ := ha.inverse_exists
  have u : EqOn a id (sphere 3) := by
    rw [← face_image (by decide : 3 < 10)]
    exact he.mono (image_mono (face_subset_collar hr))
  have v : EqOn b id (sphere 3) := by
    intro x hx
    have e := hl (sphere_disk_subset 3 hx)
    rwa [u hx] at e
  let H : Motion false (disk 4) (point '' collar r) :=
    ⟨Alexander.F a,Alexander.F b,Alexander.track ha u,Alexander.track hb v,
      Alexander.inverse ha hl,Alexander.inverse hb hr',fun x _ => Alexander.start _ x,
      fun _ ht _ hx => alexander_fixed he ht hx⟩
  obtain ⟨J,f,t,_⟩ := recover (by decide) H
  refine ⟨J,f,fun x => ?_⟩
  have e : Alexander.F a (1,point x) = (1,point (J.atTime 1 x)) := t 1 x
  rw [Alexander.positive _ one_ne_zero,inv_one,one_smul,one_smul,
    Alexander.extend_in _ (point_mem (by decide) x)] at e
  exact congrArg Prod.snd e

end Brunnian.StandardDisk
