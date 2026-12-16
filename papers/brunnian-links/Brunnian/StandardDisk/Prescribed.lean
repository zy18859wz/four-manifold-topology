module

public import Brunnian.StandardDisk.Parallel

/-!
# Prescribed standard disk systems

All ordered systems of distinct interior points occur, with literal
rounded fibers in the original coordinates. More generally, any
family of parallel subsets can be parametrized by neat disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Function Set
open StandardSphere (pad pad_embedding)

variable {m : ℕ}

theorem recover_parallel (P : Relative.NeatExtension) (X : Fin m → Set (B 4))
    (h : Relative.ParallelDisks (marks X)) :
    ∃ U : Link m, U.Parallel ∧ U.component = X := by
  obtain ⟨U,e⟩ := recover_link ((h.standard P).some.link standard_disks)
  refine ⟨U,U.parallel_iff.mpr (e.symm ▸ h),?_⟩
  exact funext fun i => (point_inj (by decide : 4 ≤ 10)).image_injective (congrFun e i)

theorem parallel_points (P : Relative.NeatExtension) (q : Fin m → ℝ × ℝ)
    (inj : Injective q) (small : ∀ i, (q i).1 ^ 2 + (q i).2 ^ 2 < 1) :
    ∃ U : Link m, U.Parallel ∧
      ∀ i, Subtype.val '' U.component i = Product.round '' Product.fiber (q i) := by
  let X i := Relative.Fibers.round '' Relative.Fibers.fiber (q i)
  have h : Relative.ParallelDisks X := by
    refine ⟨q,id,inj,small,IsDiff.id _,fun i => ?_,fun _ => image_id _⟩
    have sub : Relative.Fibers.fiber (q i) ⊆ Relative.block := fun _ hx => hx.1
    exact (image_mono sub).trans Relative.Fibers.top.image.le
  obtain ⟨U,e⟩ := recover_link ((h.standard P).some.link standard_disks)
  refine ⟨U,U.parallel_iff.mpr (e.symm ▸ h),fun i => ?_⟩
  apply (pad_embedding (by decide : 4 ≤ 10)).injective.image_injective
  rw [Product.rounded_fiber,← image_comp]
  exact congrFun e i

end Brunnian.StandardDisk
