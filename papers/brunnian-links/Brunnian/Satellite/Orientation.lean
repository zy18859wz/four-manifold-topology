module

public import Brunnian.Satellite.Construction

/-!
# Choosing the positive satellite identification

On a connected full-dimensional part of the oriented sphere we may test
the orientation on one disk, by the parametrized disk theorem. The test
uses a genuine ambient isotopy. A reflection of the normal coordinate
extends the change of sign from a disk to the whole cap.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits
open scoped ContDiff

/-- A smooth map agrees with an ambient isotopy from the identity on
a parametrized full-dimensional disk in its domain. -/
def PositiveGerm (f : V → V) (X : Region) : Prop :=
  ∃ (a : V → V) (H : Motion true (sphere 4) ∅),
    IsEmb a (disk 4) X ∧ EqOn (H.last ∘ a) (f ∘ a) (disk 4)

namespace NormalChart
open Stereo

def mirror (x : V) : V := fun i => if i = 0 then -x i else x i

theorem mirror_sq (x : V) : mirror (mirror x) = x := by
  funext i
  simp [mirror]
  split <;> simp

theorem mirror_cap : IsDiff mirror cap cap := by
  have h : MapsTo mirror cap cap := by
    intro x hx
    refine ⟨fun j hj => ?_,?_,?_⟩
    · simp [mirror,show j ≠ 0 by omega,hx.1 j hj]
    · have he := hx.2.1
      simpa [mirror,squareSum02] using he
    · have he := hx.2.2
      simpa [mirror,squareSum25] using he
  have c : ContDiff ℝ ∞ mirror := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0 <;> simp [mirror,hi] <;> fun_prop
  exact ⟨⟨h,.of_contDiff c,mirror,fun x _ => mirror_sq x,.of_contDiff c⟩,
    fun x hx => ⟨mirror x,h hx,mirror_sq x⟩⟩

def rad (x : V) := 1 - (x 2 / 2)^2 - (x 3 / 2)^2
def small (x : V) := pt (x 0/2) (x 1/2) (√(rad x)) (x 2/2) (x 3/2)
def undo (x : V) := pt (2*x 0) (2*x 1) (2*x 3) (2*x 4) 0

theorem rad_pos (x : V) (hx : x ∈ disk 4) : 0 < rad x := by
  have h := hx.2
  rw [sq4] at h
  unfold rad
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem small_emb : IsEmb small (disk 4) cap := by
  have a : ContDiff ℝ ∞ rad := by unfold rad; fun_prop
  let U := {x | 0 < rad x}
  have hu : IsOpen U := isOpen_lt continuous_const a.continuous
  have sm : ContDiffOn ℝ ∞ small U := by
    apply smooth_pt
    · fun_prop
    · fun_prop
    · exact a.contDiffOn.sqrt (fun z hz => (show 0 < rad z from hz).ne')
    · fun_prop
    · fun_prop
  have su : ContDiff ℝ ∞ undo := by
    rw [← contDiffOn_univ]
    apply smooth_pt <;> fun_prop
  refine ⟨?_,fun x hx => ⟨U,hu,rad_pos x hx,small,sm,fun _ _ => rfl⟩,undo,?_,.of_contDiff su⟩
  · intro x hx
    have h := hx.2
    rw [sq4] at h
    refine ⟨pt_plane _ _ _ _ _,?_,?_⟩
    · rw [squareSum02]
      change (x 0/2)^2 + (x 1/2)^2 ≤ 1
      nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]
    · rw [squareSum25]
      change (√(rad x))^2 + (x 2/2)^2 + (x 3/2)^2 = 1
      rw [Real.sq_sqrt (rad_pos x hx).le]
      unfold rad
      ring
  · intro x hx
    change pt (2*(x 0/2)) (2*(x 1/2)) (2*(x 2/2)) (2*(x 3/2)) 0 = x
    simpa only [show ∀ a : ℝ, 2*(a/2) = a from fun a => by ring] using unpack4 hx.1

theorem equivariant (x : V) : mirror (small x) = small (mirror x) := by
  funext i
  by_cases h : i = 0
  · subst i
    change -(x 0/2) = -x 0/2
    ring
  have hh : i.val ≠ 0 := by omega
  simp [mirror,small,rad,pt,h,hh]

end NormalChart

/-- The two parametrized disk isotopy classes in the oriented sphere.
Only the assertion that one of the two signs works is needed. -/
def DiskSigns : Prop :=
  ∀ {a b : V → V}, IsEmb a (disk 4) (sphere 4) → IsEmb b (disk 4) (sphere 4) →
    ∃ H : Motion true (sphere 4) ∅, EqOn (H.last ∘ a) b (disk 4) ∨
      EqOn (H.last ∘ a) (b ∘ NormalChart.mirror) (disk 4)

variable {ι : Type} {U : LinkData ι} {M : Four} {K : Tubed M} {t : V → V}

open NormalChart in
theorem positive_identification (P : AxisInputs) (signs : DiskSigns)
    (h : M.pts = sphere 4) (K : Tubed M) (ht : IsEmb t handle (sphere 4)) :
    ∃ f, IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap) ∧
      PositiveGerm f (sphere 4 \ t '' int4 handle) := by
  obtain ⟨a,ha⟩ := (axis_exterior P ht).symm
  obtain ⟨b,hb,hl,_⟩ := ha.inverse_exists
  have c := ha.toIsEmb.comp small_emb
  have k := Partner.emb_target K.emb h.le
  obtain ⟨H,he⟩ := signs (Partner.emb_target c sdiff_subset) (k.comp small_emb)
  rcases he with e|e
  · refine ⟨_,K.emb.onto_image.comp hb,_,H,c,fun z hz => ?_⟩
    exact (e hz).trans (congrArg K.tube (hl (small_emb.maps hz)).symm)
  · refine ⟨_,K.emb.onto_image.comp (mirror_cap.comp hb),_,H,c,fun z hz => ?_⟩
    exact (e hz).trans (congrArg K.tube (((equivariant z).symm).trans
      (congrArg mirror (hl (small_emb.maps hz)).symm)))

def Satellite.Positive {w : FreeGroup ι} {D : LinkData ι} (S : Satellite K w U D) : Prop :=
  PositiveGerm S.f (sphere 4 \ S.t '' int4 handle)

theorem positive_satellite [Finite ι] (P : AxisInputs) (signs : DiskSigns)
    (dim : DimensionInputs) (realize : RealizeCircles) (K : Tubed M) (hM : M.pts = sphere 4)
    (un : Spanned U.L (sphere 4)) (b : FreeGroup ι ≃* U.X.π)
    (hb : MeridianBasis U.X U.u b) (w : FreeGroup ι) :
    ∃ (D : LinkData ι) (S : Satellite K w U D), S.b = b ∧ S.Positive := by
  obtain ⟨a,ha,hw⟩ := realize_one realize (U.oriented P.link dim) (b w)
  obtain ⟨g,hg,hp⟩ := positive_identification P signs hM K
    (Partner.emb_target (Partner.emb_region ha) U.exterior_sub)
  obtain ⟨D,S,e,he,ef⟩ := satellite_from P.link P.shapes.capFace hM un b hb ha hw hg
  refine ⟨D,S,he,?_⟩
  rwa [Satellite.Positive,ef,e]

end Brunnian
