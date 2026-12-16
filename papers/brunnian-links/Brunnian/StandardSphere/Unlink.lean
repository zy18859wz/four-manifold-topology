module

public import Brunnian.StandardSphere.Motion
public import Brunnian.StandardSphere.Disk

/-!
# Comparing unlink and finite disk statements

Disjointness and the specified boundary subsets are preserved in both
directions. The finite disk theorem in the appendix implies the disk
motion statement for the standard four-sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Appendix Set Function Manifold
open scoped ContDiff Manifold

namespace StandardSphere

variable {ι : Type} {a : ι → V → V} {k : ι → E 3 → S 4}

theorem disjoint_disks_iff
    (e : ∀ i, point '' (k i '' Metric.closedBall 0 1) = a i '' disk 3) :
    (Pairwise fun i j => Disjoint (k i '' Metric.closedBall 0 1) (k j '' Metric.closedBall 0 1)) ↔
      Pairwise fun i j => Disjoint (a i '' disk 3) (a j '' disk 3) := by
  have key (i j : ι) :
      Disjoint (k i '' Metric.closedBall 0 1) (k j '' Metric.closedBall 0 1) ↔
        Disjoint (a i '' disk 3) (a j '' disk 3) := by
    rw [← e i,← e j,disjoint_image_iff (point_inj (by decide : 4 < 10))]
  exact ⟨fun h i j hij => (key i j).mp (h hij),fun h i j hij => (key i j).mpr (h hij)⟩

theorem recover_disks (h : ∀ i, IsEmb (a i) (disk 3) (sphere 4))
    (d : Pairwise fun i j => Disjoint (a i '' disk 3) (a j '' disk 3)) :
    ∃ k : ι → E 3 → S 4, (∀ i, IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ (k i)) ∧
      (Pairwise fun i j => Disjoint (k i '' Metric.closedBall 0 1) (k j '' Metric.closedBall 0 1)) ∧
      (∀ i, point '' (k i '' Metric.closedBall 0 1) = a i '' disk 3) ∧
      ∀ i, point '' (k i '' Metric.sphere 0 1) = a i '' sphere 2 := by
  choose k hk hd hb using fun i => recover_disk (by decide : 2 < 10) (by decide : 4 < 10) (h i)
  exact ⟨k,hk,(disjoint_disks_iff hd).mpr d,hd,hb⟩

theorem spanned_iff (L : ι → Set (S 4)) :
    Spanned (marks L) (sphere 4) ↔
    ∃ k : ι → E 3 → S 4, (∀ i, IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ (k i)) ∧
      (Pairwise fun i j => Disjoint (k i '' Metric.closedBall 0 1) (k j '' Metric.closedBall 0 1)) ∧
      ∀ i, k i '' Metric.sphere 0 1 = L i := by
  constructor
  · rintro ⟨a,h,d,b⟩
    obtain ⟨k,hk,dk,_,bk⟩ := recover_disks h d
    exact ⟨k,hk,dk,fun i =>
      (point_inj (by decide : 4 < 10)).image_injective ((bk i).trans (b i))⟩
  · rintro ⟨k,hk,dk,bk⟩
    choose a ha hd hb using fun i => realize_disk (by decide : 2 < 10) (by decide : 4 < 10) (hk i)
    refine ⟨a,ha,(disjoint_disks_iff hd).mp dk,fun i => ?_⟩
    rw [← hb i,bk i]
    rfl

end StandardSphere

namespace Appendix
open StandardSphere

theorem Link.isUnlink_iff {m : ℕ} (L : Link 2 m) :
    L.IsUnlink ↔ Spanned L.coordinates (sphere 4) :=
  (spanned_iff L.component).symm

/-- The appendix's finite disk theorem suffices for the disk motion in
dimension four, with arbitrary finite labels. -/
theorem FiniteDiskTheorem.diskIsotopy (h : FiniteDiskTheorem) : DiskIsotopy := by
  intro ι _ a b ha hb da db
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨f,hf,df,af,_⟩ := recover_disks ha da
  obtain ⟨g,hg,dg,bg,_⟩ := recover_disks hb db
  obtain ⟨J,hJ⟩ := h 3 4 (Fintype.card ι) (by decide) (by decide)
    (f ∘ e.symm) (g ∘ e.symm) (fun i => hf (e.symm i)) (fun i => hg (e.symm i))
    (fun _ _ hne => df (e.symm.injective.ne hne)) (fun _ _ hne => dg (e.symm.injective.ne hne))
  have im (i : ι) : J.atTime 1 '' (f i '' Metric.closedBall 0 1) =
      g i '' Metric.closedBall 0 1 := by
    rw [← image_comp]
    apply image_congr
    intro x hx
    simpa only [comp_apply,e.symm_apply_apply] using hJ (e i) x hx
  have k := (smooth_empty_iff (by decide : 4 < 10) (fun i => f i '' Metric.closedBall 0 1)
    (fun i => g i '' Metric.closedBall 0 1)).mp ⟨J,im⟩
  obtain ⟨H,hH⟩ := k
  refine ⟨H,fun i => ?_⟩
  change H.last '' (a i '' disk 3) = b i '' disk 3
  rw [← af i,← bg i]
  exact hH i

end Appendix
end Brunnian
