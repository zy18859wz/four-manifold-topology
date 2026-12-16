module

public import Brunnian.Bing.Radial

/-!
# The two disks on the zero section

All subsequent arguments allow any pair of disjoint disk embeddings.
A concrete choice has centers at opposite poles and is contained in
the corresponding open hemispheres.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

theorem compact_disk (n : ℕ) : IsCompact (disk n) := by
  have hc : IsCompact {x : V | ∀ j, x j ∈ Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hp : IsClosed (plane n) := by
    have eq : plane n = ⋂ j : Fin 10, ⋂ _ : n ≤ j.val, {x : V | x j = 0} := by
      ext x
      simp [plane]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  have hs : Continuous (squareSum 0 n) := by
    unfold squareSum
    apply continuous_finsetSum
    intro j _
    split <;> fun_prop
  refine hc.of_isClosed_subset (hp.inter (isClosed_le hs continuous_const)) ?_
  intro x hx j
  by_cases h : n ≤ j.val
  · rw [hx.1 j h]
    norm_num
  · have he : x j^2 ≤ squareSum 0 n x := by
      let f (k : Fin 10) := if 0 ≤ k.val ∧ k.val < n then x k ^2 else 0
      have hn (k : Fin 10) (_ : k ∈ Finset.univ) : 0 ≤ f k := by
        unfold f
        split <;> positivity
      have e := Finset.single_le_sum hn (Finset.mem_univ j)
      show x j^2 ≤ ∑ k : Fin 10, f k
      exact le_trans (by simp [f,lt_of_not_ge h]) e
    have ht := he.trans hx.2
    exact ⟨by nlinarith,by nlinarith⟩

theorem compact_circle : IsCompact (sphere 1) := by
  have e : sphere 1 = disk 2 ∩ {x | Round.u x = 1} :=
    Set.ext fun _ => ⟨fun h => ⟨sphere_disk_subset 1 h,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]
  exact (compact_disk 2).inter_right (isClosed_eq Round.smooth_u.continuous continuous_const)

theorem unpack2 {x : V} (hx : x ∈ plane 2) : pt (x 0) (x 1) 0 0 0 = x := by
  have h := unpack3 (show x ∈ plane 3 from fun j hj => hx j (by omega))
  rw [hx 2 (by decide)] at h
  exact h

theorem pt_plane2 (a b : ℝ) : pt a b 0 0 0 ∈ plane 2 := by
  intro j hj
  unfold pt
  split_ifs <;> first | rfl | omega

def openDisk : Region := {x ∈ disk 2 | Round.u x < 1}

theorem circle_outside {x : V} (hx : x ∈ sphere 1) : x ∉ openDisk :=
  fun h => h.2.ne hx.2

theorem disk_split : openDisk ∪ sphere 1 = disk 2 := by
  refine Subset.antisymm (union_subset (fun _ h => h.1) (sphere_disk_subset 1)) ?_
  intro x hx
  exact hx.2.lt_or_eq.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx.1,h⟩)

/-- An arbitrary choice of disjoint attaching disks. -/
structure Disks where
  δ : Fin 2 → V → V
  chart : ∀ i, IsEmb (δ i) (disk 2) belt
  apart : Pairwise fun i j => Disjoint (δ i '' disk 2) (δ j '' disk 2)

namespace Disks

def pole (s : ℝ) (x : V) := pt 0 0 (s * √(1-Round.u x/4)) (x 0/2) (x 1/2)

theorem pole_pos {x : V} (hx : x ∈ disk 2) : 0 < 1 - Round.u x / 4 := by
  linarith [show Round.u x ≤ 1 from hx.2]

theorem pole_emb {s : ℝ} (hs : s^2 = 1) : IsEmb (pole s) (disk 2) belt := by
  let g := fun y : V => pt (2*y 3) (2*y 4) 0 0 0
  refine ⟨?_,?_,g,?_,.of_contDiff ?_⟩
  · intro x hx
    refine ⟨⟨pt_plane _ _ _ _ _,?_,?_⟩,rfl,rfl⟩
    · rw [squareSum02]
      norm_num [pole,pt]
    · rw [squareSum25]
      change (s * √(1-Round.u x/4))^2 + (x 0/2)^2 + (x 1/2)^2 = 1
      rw [mul_pow,hs,Real.sq_sqrt (pole_pos hx).le,Round.u,squareSum02]
      ring
  · have h : ContDiff ℝ ∞ (fun x => 1 - Round.u x / 4) := by
      exact contDiff_const.sub (Round.smooth_u.div_const _)
    have e := (Round.smooth_root h (X := disk 2) (fun _ hx => pole_pos hx)).1
    let f := fun z : ℝ × V => pt 0 0 (s*z.1) (z.2 0/2) (z.2 1/2)
    have hf : ContDiff ℝ ∞ f := by apply smooth_code <;> fun_prop
    exact smooth_eval hf (smooth_pair e (SmoothOn.id _))
  · intro x hx
    change pt (2*(x 0/2)) (2*(x 1/2)) 0 0 0 = x
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact unpack2 hx.1
  · apply smooth_code <;> fun_prop

theorem pole_disjoint : Disjoint (pole 1 '' disk 2) (pole (-1) '' disk 2) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have h : -1 * √(1 - Round.u y / 4) = 1 * √(1 - Round.u x / 4) := congrFun e 2
  linarith [Real.sqrt_pos.mpr (pole_pos hx),Real.sqrt_pos.mpr (pole_pos hy)]

def standard : Disks where
  δ i := if i = 0 then pole 1 else pole (-1)
  chart i := by split <;> apply pole_emb <;> norm_num
  apart := by
    intro i j h
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pole_disjoint
    · exact pole_disjoint.symm

theorem centers :
    standard.δ 0 0 = pt 0 0 1 0 0 ∧ standard.δ 1 0 = pt 0 0 (-1) 0 0 := by
  simp [standard,pole,Round.u,squareSum02]

end Disks
end Brunnian.Bing
