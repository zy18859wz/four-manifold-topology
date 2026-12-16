module

public import Brunnian.StandardDisk.SubsetHomeo
public import Brunnian.Relative.Product
public import Mathlib.Tactic.FinCases

/-!
# The product of the two unit disks and its rounding

The two coordinate pairs specify the factors of the product. An explicit
radial change of each factor gives a homeomorphism to the round ball
and a smooth equivalence away from the corner torus.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk.Product
open Set Function Topology
open Appendix (E)
open StandardSphere (pad trim pad_disk pad_boundary pad_trim pad_plane pad_embedding)
open KnotUnits
open scoped ContDiff

def firstSq (x : E 4) : ℝ := x 0 ^ 2 + x 1 ^ 2
def secondSq (x : E 4) : ℝ := x 2 ^ 2 + x 3 ^ 2

def box : Set (E 4) := {x | firstSq x ≤ 1 ∧ secondSq x ≤ 1}
def core : Set (E 4) := {x ∈ box | x 0 = 0 ∧ x 1 = 0}
def normalOpen : Set (E 4) := {x ∈ box | firstSq x < 1}
def corner : Set (E 4) := {x ∈ box | firstSq x = 1 ∧ secondSq x = 1}

def fiber (q : ℝ × ℝ) : Set (E 4) := {x ∈ box | (x 0,x 1) = q}

def round (x : E 4) : E 4 :=
  !₂[x 0 * Real.sqrt (1 - secondSq x / 2), x 1 * Real.sqrt (1 - secondSq x / 2),
     x 2 * Real.sqrt (1 - firstSq x / 2), x 3 * Real.sqrt (1 - firstSq x / 2)]

theorem box_image : pad 4 '' box = Relative.block := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact Relative.Fibers.block_iff.mpr ⟨pad_plane _,hx⟩
  · intro y hy
    obtain ⟨p,h⟩ := Relative.Fibers.block_iff.mp hy
    exact ⟨trim (by decide : 4 ≤ 10) y,h,pad_trim (by decide) p⟩

theorem sub_image (P : E 4 → Prop) (Q : V → Prop)
    (h : ∀ x ∈ box, P x ↔ Q (pad 4 x)) :
    pad 4 '' {x ∈ box | P x} = {y ∈ Relative.block | Q y} := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨box_image.le (mem_image_of_mem _ hx),(h x hx).mp hp⟩
  · rintro y ⟨hy,hq⟩
    obtain ⟨x,hx,rfl⟩ := box_image.ge hy
    exact ⟨x,⟨hx,(h x hx).mpr hq⟩,rfl⟩

theorem core_image : pad 4 '' core = Relative.core :=
  sub_image _ _ (fun _ _ => Iff.rfl)

theorem normalOpen_image : pad 4 '' normalOpen = Relative.normalOpen := by
  apply sub_image
  intro x _
  rw [squareSum02]
  rfl

theorem second_eq (x : E 4) : squareSum 2 4 (pad 4 x) = secondSq x := by
  have e (z : V) : squareSum 2 4 z = z 2 ^ 2 + z 3 ^ 2 := by
    norm_num [squareSum,Fin.sum_univ_succ]
  rw [e]
  rfl

theorem corner_image : pad 4 '' corner = Relative.corner := by
  apply sub_image
  intro x _
  rw [squareSum02,second_eq]
  rfl

theorem fiber_image (q : ℝ × ℝ) : pad 4 '' fiber q = Relative.Fibers.fiber q :=
  sub_image _ _ (fun _ _ => Iff.rfl)

theorem round_formula (x : E 4) : Relative.Fibers.round (pad 4 x) = pad 4 (round x) := by
  funext j
  fin_cases j <;> rfl

theorem round_rep (A : Set (E 4)) : Represents Relative.Fibers.round round A :=
  fun x _ => round_formula x

theorem rounded_fiber (q : ℝ × ℝ) :
    pad 4 '' (round '' fiber q) = Relative.Fibers.round '' Relative.Fibers.fiber q := by
  rw [← fiber_image q,(round_rep _).image]

theorem homeomorphism : ∃ e : box ≃ₜ closed 4, ∀ x : box, round x.val = (e x).val := by
  apply (round_rep box).homeo (by decide) (by decide)
  unfold closed
  rw [box_image,pad_disk (by decide : 4 ≤ 10)]
  exact Relative.Fibers.top

theorem off_corner :
    DiffeomorphismOn round (box \ corner) (closed 4 \ round '' corner) := by
  let h : 4 ≤ 10 := by decide
  apply ((round_rep _).diff_iff h h).mp
  unfold closed
  rw [image_sdiff (pad_embedding h).injective,image_sdiff (pad_embedding h).injective,
    ← (round_rep corner).image,box_image,corner_image,pad_disk h]
  exact Relative.Fibers.off_corner

theorem boundary {x : E 4} (hx : x ∈ box) :
    round x ∈ Metric.sphere 0 1 ↔ firstSq x = 1 ∨ secondSq x = 1 := by
  have e := Relative.Fibers.boundary (box_image.le (mem_image_of_mem _ hx))
  rw [round_formula,← pad_boundary (by decide : 3 < 10),
    (pad_embedding (by decide : 4 ≤ 10)).injective.mem_set_image] at e
  exact e

end Brunnian.StandardDisk.Product
