module

public import Brunnian.StandardDisk.Link
public import Brunnian.StandardDisk.Product
public import Brunnian.Relative.Parallel

/-!
# Standard systems of parallel disks

An ambient diffeomorphism of the closed four-ball takes the components
to the rounded product fibers over distinct interior points of the first
disk. The positions of these points are arbitrary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk.Link
open Function Set
open StandardSphere (pad pad_embedding)

variable {m : ℕ} (L : Link m)

def Parallel : Prop :=
  ∃ (q : Fin m → ℝ × ℝ) (e : B 4 ≃ₜ B 4), Injective q ∧
    (∀ i, (q i).1 ^ 2 + (q i).2 ^ 2 < 1) ∧ Diffeomorphism e ∧
    ∀ i, Subtype.val '' (e '' L.component i) = Product.round '' Product.fiber (q i)

theorem parallel_image_iff {a : V → V} {e : B 4 ≃ₜ B 4}
    (h : ∀ x, a (point x) = point (e x)) (i : Fin m) (q : ℝ × ℝ) :
    Subtype.val '' (e '' L.component i) = Product.round '' Product.fiber q ↔
      a '' L.coordinates i = Relative.Fibers.round '' Relative.Fibers.fiber q := by
  rw [← (pad_embedding (by decide : 4 ≤ 10)).injective.image_injective.eq_iff,
    Product.rounded_fiber,← image_comp]
  change point '' (e '' L.component i) = _ ↔ a '' (point '' L.component i) = _
  rw [← image_comp,← image_comp,show a ∘ point = point ∘ e from funext h]

theorem parallel_iff : L.Parallel ↔ Relative.ParallelDisks L.coordinates := by
  constructor
  · rintro ⟨q,e,hq,small,d,h⟩
    have eq := express_apply (by decide : 4 ≤ 10) e
    exact ⟨q,_,hq,small,realize_diff (by decide) (by decide) d eq,
      L.coordinates_subset,fun i => (L.parallel_image_iff eq i _).mp (h i)⟩
  · rintro ⟨q,a,hq,small,ha,_,h⟩
    obtain ⟨e,d,eq⟩ := (diff_iff (by decide : 4 ≤ 10) (by decide : 4 ≤ 10)).mp ha
    exact ⟨q,e,hq,small,d,fun i => (L.parallel_image_iff eq i _).mpr (h i)⟩

theorem parallel_exists (P : Relative.NeatExtension) (m : ℕ) : ∃ U : Link m, U.Parallel := by
  obtain ⟨D,hD⟩ := Relative.standard_exists (Fin m)
  obtain ⟨U,e⟩ := recover_link (hD.some.link standard_disks)
  exact ⟨U,U.parallel_iff.mpr (e.symm ▸ hD.parallel P)⟩

end Brunnian.StandardDisk.Link
