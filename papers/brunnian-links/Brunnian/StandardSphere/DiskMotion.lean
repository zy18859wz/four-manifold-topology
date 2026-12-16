module

public import Brunnian.Background.Disks
public import Brunnian.StandardSphere.Unlink

/-!
# Parametrized finite disks on round spheres

The classical disk motion input for coordinate manifolds supplies the
appendix's matching theorem for positive-dimensional disks whenever the
round sphere fits in the coordinate space. Every point of each closed
disk is matched.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix StandardSphere Manifold
open scoped Manifold ContDiff

variable {ι : Type} {n d : ℕ}

theorem StandardSphere.disk_system (hn : n < 10) (hd : d < 10) {f : ι → E (n+1) → S d}
    (hf : ∀ i, IsSmoothEmbedding (𝓡 (n+1)) (𝓡 d) ∞ (f i))
    (df : Pairwise fun i j => Disjoint (f i '' Metric.closedBall 0 1)
      (f j '' Metric.closedBall 0 1)) :
    ∃ a, Curve.System (disk (n+1)) (sphere d) a ∧
      ∀ i x, a i (pad (n+1) x) = point (f i x) := by
  choose a ha eq im _ using fun i => realize_disk_exact hn hd (hf i)
  refine ⟨a,⟨ha,?_⟩,eq⟩
  intro i j hij
  rw [← im,← im]
  exact (disjoint_image_iff (point_inj hd)).mpr (df hij)

/-- Positive-dimensional instance of the finite disk theorem for round
spheres of dimension at most nine. The labels may be any finite type. -/
theorem Disks.Parametrized.round [Finite ι] (D : Disks.Parametrized) (hd : 2 ≤ d)
    (hk : 1 ≤ n) (hlt : n < d) (hfit : d < 10) (f g : ι → E n → S d)
    (hf : ∀ i, IsSmoothEmbedding (𝓡 n) (𝓡 d) ∞ (f i))
    (hg : ∀ i, IsSmoothEmbedding (𝓡 n) (𝓡 d) ∞ (g i))
    (df : Pairwise fun i j => Disjoint (f i '' Metric.closedBall 0 1)
      (f j '' Metric.closedBall 0 1))
    (dg : Pairwise fun i j => Disjoint (g i '' Metric.closedBall 0 1)
      (g j '' Metric.closedBall 0 1)) :
    ∃ J : SmoothMotion d, ∀ i, ∀ x ∈ Metric.closedBall (0 : E n) 1,
      J.atTime 1 (f i x) = g i x := by
  obtain _ | n := n
  · omega
  have hn : n < 10 := by omega
  obtain ⟨a,ha,ea⟩ := disk_system hn hfit hf df
  obtain ⟨b,hb,eb⟩ := disk_system hn hfit hg dg
  obtain ⟨B,hB,c⟩ := sphere_body (by omega : 1 ≤ d) hfit
  have move := Disks.lower (X := B) D hk hlt (a := a) (b := b)
  rw [Body.int_eq_of_closed c,hB] at move
  obtain ⟨C,_,_,H,e⟩ := move ha hb
  have sub : point '' (∅ : Set (S d)) ⊆ sphere d \ C := by simp
  obtain ⟨J,hJ,_,_⟩ := recover_smooth hfit (H.relax sub)
  refine ⟨J,fun i x hx => point_inj hfit ?_⟩
  have t := hJ 1 (f i x)
  rw [clock_one] at t
  have q : H.last (point (f i x)) = point (J.atTime 1 (f i x)) := congrArg Prod.snd t
  rw [← q,← ea,← eb]
  exact e i ((pad_disk hn).le (mem_image_of_mem _ hx))

/-- Any prescribed matching of unlinks is realized in the available dimensions. -/
theorem Appendix.Link.match_unlinks_coordinate {m : ℕ} {L U : Link n m}
    (D : Disks.Parametrized) (hfit : n + 2 < 10)
    (hL : L.IsUnlink) (hU : U.IsUnlink) (σ : Equiv.Perm (Fin m)) :
    ∃ J : SmoothMotion (n+2), ∀ i, J.atTime 1 '' L.component i = U.component (σ i) := by
  obtain ⟨f,hf,df,bf⟩ := hL
  obtain ⟨g,hg,dg,bg⟩ := hU
  obtain ⟨J,hJ⟩ := D.round (by omega : 2 ≤ n+2) (by omega : 1 ≤ n+1)
    (by omega) hfit f (g ∘ σ) hf (fun i => hg (σ i)) df
    (fun _ _ hne => dg (σ.injective.ne hne))
  refine ⟨J,fun i => ?_⟩
  rw [← bf i,← bg (σ i),← image_comp]
  exact image_congr fun x hx => hJ i x (Metric.sphere_subset_closedBall hx)

end Brunnian
