module

public import Brunnian.Bicollar.Chart

/-!
# Normal derivative of a defining function

Vanishing on the closed disk kills all three horizontal derivatives by
unique differentiability on a convex cylinder. The ambient projection
kills the remaining directions outside the four-plane.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar.Chart
open Set Function Filter Topology
open scoped ContDiff

variable {b : V → V} {F : V → ℝ} (w : Chart b)

theorem zero (hF : Bing.Coorients F (b '' disk 3)) {x : V} (hx : x ∈ disk 3) :
    (F ∘ w.coord) x = 0 := by
  rw [comp_apply,w.coord_eq (three_four hx.1),w.on_disk hx]
  exact hF.zero _ (mem_image_of_mem _ hx)

theorem horizontal (hF : Bing.Coorients F (b '' disk 3)) {x : V} (hx : x ∈ disk 3)
    (v : V) : fderiv ℝ (F ∘ w.coord) x (proj 3 v) = 0 := by
  let G := F ∘ w.coord
  have h : HasFDerivAt G (fderiv ℝ G x) (proj 3 x) := by
    rw [fixed hx.1]
    exact ((hF.smooth.comp w.smooth).differentiable (by simp) x).hasFDerivAt
  have e : EqOn (G ∘ proj 3) (fun _ => (0 : ℝ)) {x | rho x ≤ 1} :=
    fun _ hy => w.zero hF (proj_disk hy)
  have hx' : rho x ≤ 1 := (rho_le x).mpr hx.2
  have hf := (h.comp x (proj 3).hasFDerivAt).hasFDerivWithinAt
    (s := {x | rho x ≤ 1})
  have c := (hasFDerivAt_const (0 : ℝ) x (𝕜 := ℝ)).hasFDerivWithinAt.congr e (e hx')
  exact DFunLike.congr_fun ((unique_solid x hx').eq hf c) v

theorem direction (hF : Bing.Coorients F (b '' disk 3)) {x : V} (hx : x ∈ plane 4)
    (v : V) : fderiv ℝ (F ∘ w.coord) x (proj 4 v) = fderiv ℝ (F ∘ w.coord) x v := by
  let G := F ∘ w.coord
  have h : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hF.smooth.comp w.smooth).differentiable (by simp) x).hasFDerivAt
  have d : HasFDerivAt G (fderiv ℝ G x) (proj 4 x) := by rwa [fixed hx]
  have e : G ∘ proj 4 = G := by
    funext y
    change F (w.coord (proj 4 y)) = _
    rw [w.coord_eq (mem 4 y)]
    rfl
  have c := d.comp x (proj 4).hasFDerivAt
  rw [e] at c
  exact DFunLike.congr_fun (c.unique h) v

theorem normal (hF : Bing.Coorients F (b '' disk 3)) {x : V} (hx : x ∈ disk 3) :
    fderiv ℝ (F ∘ w.coord) x vertical ≠ 0 := by
  obtain ⟨v,hv⟩ := w.regular hF hx
  intro hz
  rw [← w.direction hF (three_four hx.1) v,split,map_add,map_smul,w.horizontal hF hx v,hz,
    smul_zero,add_zero] at hv
  exact zero_ne_one hv

end Brunnian.Bicollar.Chart
