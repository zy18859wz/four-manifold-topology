module

public import Brunnian.Relative.Parallel
public import Brunnian.Relative.Family

/-!
# A single system of spanning disks for the common boundary unlink

The standard front of each parallel sphere meets the equator in the
boundary of the middle slice of its spanning ball. The inverse chart
therefore gives a simultaneous choice back in the original boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.BoundaryUnlink
open Function Set

variable {ι : Type} {t : ℝ} {Δ L : ι → Region} {Z : Four}

theorem flat_sub (x : V) (hx : x ∈ disk 2) : x ∈ disk 3 := by
  refine ⟨fun j hj => hx.1 j (by omega), ?_⟩
  rw [squareSum03, hx.1 2 (by decide), zero_pow (by decide : 2 ≠ 0), add_zero]
  have h := hx.2
  rwa [squareSum02] at h

theorem on_flat (h : |t| < 1) : IsEmb (spanBall t) (disk 2) equator := by
  apply (span_embedding h).restrict (fun x hx => flat_sub x hx)
  intro x hx
  exact equator_iff.mpr ⟨span_sphere h _, by rw [span_height,hx.1 2 (by decide),mul_zero]⟩

theorem flat_circle (h : |t| < 1) : spanBall t '' sphere 1 = front t ∩ equator := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have a := (on_flat h).maps (sphere_disk_subset 1 hx)
    have b : x ∈ sphere 2 := by
      refine ⟨fun j hj => hx.1 j (by omega), ?_⟩
      rw [squareSum03,hx.1 2 (by decide),zero_pow (by decide : 2 ≠ 0),add_zero]
      have e := hx.2
      rwa [squareSum02] at e
    exact ⟨⟨(span_image h).le ⟨_,b,rfl⟩,a.1⟩,a⟩
  · rintro ⟨hy,he⟩
    obtain ⟨x,hx,rfl⟩ := (span_front h).ge hy
    have z := (equator_iff.mp he).2
    rw [span_height] at z
    have e : x 2 = 0 := (mul_eq_zero.mp z).resolve_left
      (mul_pos (width_pos h) (KnotUnits.Stereo.amp_pos (q_nonneg x))).ne'
    refine ⟨x,⟨?_,?_⟩,rfl⟩
    · intro j hj
      by_cases j2 : j = 2
      · rwa [j2]
      exact hx.1.1 j (by omega)
    · have u := hx.1.2
      rw [squareSum03,e,zero_pow (by decide : 2 ≠ 0),add_zero] at u
      rwa [squareSum02]

/-- The common boundary has explicit disjoint smooth spanning disks in the original sphere. -/
theorem boundary_unlink (c : StandardChart Δ) (d : DiskConclusion Δ L Z) :
    ∃ b : ι → V → V, (∀ i, IsEmb (b i) (disk 2) (sphere 3)) ∧
      (Pairwise fun i j => Disjoint (b i '' disk 2) (b j '' disk 2)) ∧
      ∀ i, b i '' sphere 1 = L i ∩ sphere 3 := by
  obtain ⟨k,hk,hl,_⟩ := c.diff.inverse_exists
  have edge := c.on_edge standard_disks
  have kedge := hk.toIsEmb.on_image equator_sub
    (LeftInvOn.undo_image hl (sphere_disk_subset 3) edge)
  refine ⟨fun i => k ∘ spanBall (c.t i),fun i => kedge.toIsEmb.comp (on_flat (c.small i)),?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have a := kedge.inj ((on_flat (c.small j)).maps hy) ((on_flat (c.small i)).maps hx) e
    exact disjoint_left.mp (c.separated hij) ⟨x,flat_sub x hx,rfl⟩ ⟨y,flat_sub y hy,a⟩
  · intro i
    rw [image_comp,flat_circle (c.small i),d.boundary]
    apply LeftInvOn.undo_image hl (inter_subset_left.trans (c.subset i))
    rw [c.diff.inj.image_inter (c.subset i) (sphere_disk_subset 3), c.image, edge]

end Brunnian.Relative.BoundaryUnlink

namespace Brunnian.Relative
open Set Function

theorem DiskFamily.fixed_unlink {m : ℕ} {Δ : Fin m → Region}
    {L : ℕ → Fin m → Region} {Z : ℕ → Four} (f : DiskFamily Δ L Z)
    (c : StandardChart Δ) :
    ∃ b : Fin m → V → V, (∀ i, IsEmb (b i) (disk 2) (sphere 3)) ∧
      (Pairwise fun i j => Disjoint (b i '' disk 2) (b j '' disk 2)) ∧
      (∀ i, b i '' sphere 1 = Δ i ∩ sphere 3) ∧
      ∀ n i, b i '' sphere 1 = L n i ∩ sphere 3 := by
  obtain ⟨b,t,p,h⟩ := BoundaryUnlink.boundary_unlink c (f.members 0)
  have e (i) := (h i).trans ((f.members 0).boundary i)
  exact ⟨b,t,p,e,fun n i => (e i).trans ((f.members n).boundary i).symm⟩

end Brunnian.Relative
