module

public import Formal.Inputs
public import Formal.VisualDescent
public import Formal.Compression

@[expose] public section
noncomputable section
namespace Niu
open Topology

/-- In the visual coordinates the closed normal tube occupies the inner half-disk. -/
def halfW (w : W) : W :=
  (w.1, ⟨(1/2 : ℝ) • w.2.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    linarith [disk_le w.2]⟩)

theorem halfW_norm (w : W) : ‖(halfW w).2.val‖ ≤ 1/2 := by
  change ‖(1/2 : ℝ) • w.2.val‖ ≤ 1/2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith [disk_le w.2]

theorem halfW_onto (w : W) (h : ‖w.2.val‖ ≤ 1/2) : ∃ u : W, w = halfW u := by
  let u : W := (w.1, ⟨(2 : ℝ) • w.2.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    linarith⟩)
  refine ⟨u, Prod.ext rfl (Subtype.ext ?_)⟩
  change w.2.val = (1/2 : ℝ) • (2 : ℝ) • w.2.val
  rw [smul_smul]
  norm_num

namespace NormalBoundary
variable {X Z : Type} [MetricSpace X] [MetricSpace Z]
  {v : Visual X Z} {c : ℝ → X} {N : Strip → X} (b : NormalBoundary v c N)

theorem interior (w : W) : b.r w ∈ Set.range v.ι ↔ ‖w.2.val‖ < 1 := by
  constructor
  · intro hw
    exact (disk_le w.2).lt_of_ne (fun h => b.ideal w h hw)
  · intro hw
    exact ⟨_, (b.formula w hw).symm⟩

theorem covers (x : X) : ∃ w : W, b.r w = v.ι x := by
  change v.ι x ∈ Set.range b.r
  rw [b.range_eq]
  rintro (h|h)
  · exact b.neg_ideal ⟨x,h⟩
  · exact b.pos_ideal ⟨x,h⟩

theorem half (w : W) : b.r (halfW w) = v.ι (N (inc w)) := by
  have h := halfW_norm w
  rw [b.formula _ (by linarith : ‖(halfW w).2.val‖ < 1), factor, ite_eq_left h]
  change v.ι (N (w.1, (2 : ℝ) • (1/2 : ℝ) • w.2.val)) = v.ι (N (w.1,w.2.val))
  rw [smul_smul]
  norm_num

variable {G M : Type} [Group G] [TopologicalSpace M] [ChartedSpace Euc4 M]
  {d : Deck G M X} {g : G}

def toRadial (h : NormalMap d g c N) : Radial v (d.ρ g) where
  r := b.r
  emb := b.emb
  inside := b.interior
  onto := b.covers
  translate := by
    intro w x hw n
    have hi := (b.interior w).mp ⟨x,hw.symm⟩
    have hx := v.openEmb.injective ((b.formula w hi).symm.trans hw)
    rw [b.formula (w.1+n,w.2) hi, ← hx, ← map_zpow]
    exact congrArg v.ι (h.periodic n (w.1, factor ‖w.2.val‖ • w.2.val))

theorem descend_half (h : NormalMap d g c N) (F : X ≃ₜ X) (hc : Commute F (d.ρ g))
    (hb : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) (f : ↥Rel)
    (he : ∀ z, F (N z) = N (preferred f z)) (w : W) :
    ((b.toRadial h).descend F hc hb).val (proj (halfW w)) = proj (halfW (liftW f w)) := by
  apply (b.toRadial h).descend_apply F hc hb (b.half w)
  rw [he, preferred_inc]
  exact b.half _

theorem descend_out (h : NormalMap d g c N) (F : X ≃ₜ X) (hc : Commute F (d.ρ g))
    (hb : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) (f : ↥Rel)
    (he : ∀ z, F (N z) = N (preferred f z)) (w : W) (hw : 1/2 < ‖w.2.val‖) :
    ((b.toRadial h).descend F hc hb).val (proj w) = proj w := by
  rcases (disk_le w.2).eq_or_lt with e | hi
  · exact rel_boundary _ _ e
  let z : Strip := (w.1, factor ‖w.2.val‖ • w.2.val)
  have hz : 1 ≤ ‖z.2‖ := by
    have hp : 0 < 1-‖w.2.val‖ := by linarith
    change 1 ≤ ‖factor ‖w.2.val‖ • w.2.val‖
    rw [factor, ite_eq_right hw.not_ge, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hp), one_div, inv_mul_eq_div, one_le_div hp]
    linarith
  apply (b.toRadial h).descend_apply F hc hb (x := N z) (b.formula w hi)
  rw [he, preferred_exterior f z hz]
  exact b.formula w hi

/-- This is equality of actual homeomorphisms before passing to isotopy classes. -/
theorem descend_compress (h : NormalMap d g c N) (F : X ≃ₜ X) (hc : Commute F (d.ρ g))
    (hb : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) (f : ↥Rel)
    (he : ∀ z, F (N z) = N (preferred f z)) :
    (b.toRadial h).descend F hc hb = compress f 0 (1/2) (by norm_num) (by norm_num) := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro u
  obtain ⟨w,rfl⟩ := proj_surjective u
  rcases le_or_gt ‖w.2.val‖ (1/2) with hi|ho
  · obtain ⟨a,rfl⟩ := halfW_onto w hi
    rw [b.descend_half h F hc hb f he]
    have hh := compress_on f 0 (1/2) (by norm_num) (by norm_num) (proj a) (proj (halfW a))
      rfl (by rw [zero_add]; rfl)
    apply Prod.ext
    · exact ((congrArg Prod.fst (proj_liftW f a)).trans hh.1.symm)
    · apply Subtype.ext
      rw [hh.2, zero_add, ← proj_liftW]
      rfl
  · rw [b.descend_out h F hc hb f he w ho, compress_fixed _ _ _ _ _ _ (by
      rw [sub_zero]
      exact ho.le)]

theorem descend_core (h : NormalMap d g c N) (F : X ≃ₜ X) (hc : Commute F (d.ρ g))
    (hb : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D) (f : ↥Rel)
    (he : ∀ z, F (N z) = N (preferred f z)) :
    qB ((b.toRadial h).descend F hc hb) = qB f := by
  rw [b.descend_compress h F hc hb f he, qB_compress]

end NormalBoundary

end Niu
