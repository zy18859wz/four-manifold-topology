module

public import Formal.Frame
public import Formal.Choice

@[expose] public section
noncomputable section
namespace Niu

open Topology Filter
open scoped Classical

/-- Maps of the whole strip with identity extension beyond the solid tube. -/
def Supported : Subgroup (Strip ≃ₜ Strip) where
  carrier := {f | ∀ z, 1 ≤ ‖z.2‖ → f z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f h hf hh z hz
    change f (h z) = z
    rw [hh z hz,hf z hz]
  inv_mem' := by
    intro f hf z hz
    exact f.symm_apply_eq.mpr (hf z hz).symm

theorem keeps_disk (f : ↥Supported) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    ‖(f.val z).2‖ ≤ 1 := by
  by_contra! h
  have hf : f.val z = z := f.val.injective (f.property _ h.le)
  exact (not_lt_of_ge hz) (hf ▸ h)

structure Packing (I X : Type) [MetricSpace X] where
  φ : I → Strip ≃ₜ X
  separate : ∀ i j (z w : Strip), ‖z.2‖ ≤ 1 → ‖w.2‖ ≤ 1 → φ i z = φ j w → i = j
  finite : LocallyFinite (fun i => Set.range (fun w : W => φ i (inc w)))

namespace Packing
variable {I X : Type} [MetricSpace X] (P : Packing I X)

def cell (i : I) := Set.range (fun w : W => P.φ i (inc w))

theorem cell_iff (i : I) (x : X) : x ∈ P.cell i ↔ ‖((P.φ i).symm x).2‖ ≤ 1 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [Homeomorph.symm_apply_apply]
    exact disk_le w.2
  · intro h
    let w : W := (((P.φ i).symm x).1, ⟨((P.φ i).symm x).2,by
      rwa [Metric.mem_closedBall,dist_zero_right]⟩)
    exact ⟨w,(P.φ i).apply_symm_apply x⟩

theorem cell_unique {x : X} {i j : I} (hi : x ∈ P.cell i) (hj : x ∈ P.cell j) :
    i = j := P.separate i j _ _ ((P.cell_iff _ _).mp hi) ((P.cell_iff _ _).mp hj)
      (by rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply])

theorem closed_cell (i : I) : IsClosed (P.cell i) :=
  ((P.φ i).isClosedEmbedding.comp Frame.closed_inc).isClosed_range

def paste (u : I → ↥Supported) (x : X) : X :=
  if h : ∃ i, x ∈ P.cell i then P.φ h.choose ((u h.choose).val ((P.φ h.choose).symm x))
  else x

theorem paste_in (u : I → ↥Supported) {i : I} {x : X} (hx : x ∈ P.cell i) :
    P.paste u x = P.φ i ((u i).val ((P.φ i).symm x)) := by
  have h : ∃ i, x ∈ P.cell i := ⟨i,hx⟩
  rw [paste,dite_eq_left h,P.cell_unique h.choose_spec hx]

theorem paste_at (u : I → ↥Supported) (i : I) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    P.paste u (P.φ i z) = P.φ i ((u i).val z) := by
  rw [P.paste_in u ((P.cell_iff i _).mpr (by rw [Homeomorph.symm_apply_apply]; exact hz)),
    Homeomorph.symm_apply_apply]

theorem paste_out (u : I → ↥Supported) {x : X} (h : ¬ ∃ i, x ∈ P.cell i) :
    P.paste u x = x := dite_eq_right h

/-- This neighborhood is independent of the maps. Even at the side of a
cell there is a single formula, by exterior fixation. -/
theorem neighborhood (x : X) :
    (∃ i, ∀ᶠ y in 𝓝 x, ∀ u, P.paste u y = P.φ i ((u i).val ((P.φ i).symm y))) ∨
      (∀ᶠ y in 𝓝 x, ∀ u, P.paste u y = y) := by
  have lf : LocallyFinite P.cell := P.finite
  by_cases hc : ∃ i, x ∈ P.cell i
  · obtain ⟨i,hi⟩ := hc
    let J := {j : I // j ≠ i}
    have hcl : IsClosed (⋃ j : J, P.cell j.val) :=
      (lf.comp_injective (g := fun j : J => j.val) Subtype.val_injective).isClosed_iUnion
        (fun j => P.closed_cell j.val)
    have hx : x ∉ ⋃ j : J, P.cell j.val := by
      intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact j.property (P.cell_unique hj hi)
    left
    refine ⟨i,?_⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy u
    by_cases h : y ∈ P.cell i
    · exact P.paste_in u h
    have hn : ¬ ∃ j, y ∈ P.cell j := by
      rintro ⟨j,hj⟩
      have hji : j ≠ i := fun e => h (e ▸ hj)
      exact hy (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
    rw [P.paste_out u hn, (u i).property _ (le_of_not_ge (mt (P.cell_iff i y).mpr h)),
      Homeomorph.apply_symm_apply]
  · right
    have hh := (lf.isClosed_iUnion P.closed_cell).isOpen_compl
    filter_upwards [hh.mem_nhds (show x ∉ ⋃ i, P.cell i from mt Set.mem_iUnion.mp hc)] with y hy u
    exact P.paste_out u (mt Set.mem_iUnion.mpr hy)

theorem continuous_paste {Y : Type} [TopologicalSpace Y] (U : Y → I → ↥Supported)
    (hc : ∀ i, Continuous (fun p : Y × Strip => (U p.1 i).val p.2)) :
    Continuous (fun p : Y × X => P.paste (U p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases P.neighborhood p.2 with ⟨i,hi⟩|h
  · have hcont : Continuous (fun z : Y × X =>
        P.φ i ((U z.1 i).val ((P.φ i).symm z.2))) :=
      (P.φ i).continuous.comp ((hc i).comp (continuous_fst.prodMk
        ((P.φ i).symm.continuous.comp continuous_snd)))
    refine hcont.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hi] with z hz
    exact hz _
  · refine continuousAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
    exact hz _

theorem continuous_single (u : I → ↥Supported) : Continuous (P.paste u) :=
  (P.continuous_paste (fun _ : Unit => u)
    (fun i => (u i).val.continuous.comp continuous_snd)).comp
      (continuous_const (y := () ) |>.prodMk continuous_id)

theorem inverse (u : I → ↥Supported) :
    Function.LeftInverse (P.paste (fun i => (u i)⁻¹)) (P.paste u) := by
  intro x
  by_cases h : ∃ i, x ∈ P.cell i
  · obtain ⟨i,w,rfl⟩ := h
    change P.paste _ (P.paste u (P.φ i (inc w))) = P.φ i (inc w)
    have hw : ‖(inc w).2‖ ≤ 1 := disk_le _
    rw [P.paste_at _ _ _ hw, P.paste_at _ _ _ (keeps_disk (u i) _ hw)]
    exact congrArg (P.φ i) ((u i).val.symm_apply_apply _)
  · rw [P.paste_out u h, P.paste_out _ h]

def glue (u : I → ↥Supported) : X ≃ₜ X where
  toFun := P.paste u
  invFun := P.paste (fun i => (u i)⁻¹)
  left_inv := P.inverse u
  right_inv := by
    intro x
    simpa only [inv_inv] using P.inverse (fun i => (u i)⁻¹) x
  continuous_toFun := P.continuous_single _
  continuous_invFun := P.continuous_single _

end Packing
end Niu
