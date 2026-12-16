module

public import Brunnian.Relative.Compression
public import Brunnian.Geometry.Isotopy
public import Brunnian.Partner.Affine

/-! # Simultaneously compressing curved faces of disjoint half-balls -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function
open scoped ContDiff

def halfBall : Region := {x ∈ disk 3 | 0 ≤ x 2}
def curved : Region := {x ∈ sphere 2 | 0 ≤ x 2}
def flat : Region := {x ∈ halfBall | x 2 = 0}

theorem curved_subset : curved ⊆ halfBall :=
  fun _ hx => ⟨sphere_disk_subset 2 hx.1, hx.2⟩

theorem squareSum03 (x : V) : squareSum 0 3 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  norm_num [squareSum, Fin.sum_univ_succ]
  ring

theorem height_le {x : V} (hx : x ∈ halfBall) : x 2 ≤ 1 := by
  have h := hx.1.2
  rw [squareSum03] at h
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

def heightMap (g : ℝ → ℝ) (x : V) : V := fun i => if i = 2 then g (x 2) else x i

theorem height_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (heightMap g) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = 2
  · simp only [heightMap, h, ↓reduceIte]
    exact hg.comp (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) (2 : Fin 10))
  · simpa [heightMap, h] using (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) i)

theorem joint_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × V => heightMap (slide ε z.1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = 2
  · simp only [heightMap, h, ↓reduceIte]
    exact (slide_smooth ε).comp
      (contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin 10 => ℝ) (2 : Fin 10)).comp contDiff_snd))
  · simp only [heightMap, h, ↓reduceIte]
    exact (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) i).comp contDiff_snd

variable {ε t : ℝ}

theorem height_fixed {x : V} (he : 0 < ε) (t : ℝ) (hx : x 2 ≤ ε) :
    heightMap (slide ε t) x = x := by
  funext i
  by_cases h : i = 2 <;> simp [heightMap, h, slide_eq he t hx]

theorem height_start (ε : ℝ) : heightMap (slide ε 0) = id := by
  funext x i
  by_cases h : i = 2 <;> simp [heightMap, h, slide_start]

theorem height_pos (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times)
    {x : V} (hx : 0 < x 2) : 0 < heightMap (slide ε t) x 2 := by
  have h0 := (slide_between he hs ht hx.le).1
  obtain ⟨g, _, hg⟩ := slide_inverse he hs ht
  have hne : slide ε t (x 2) ≠ 0 :=
    fun h => hx.ne' (hg.injective (h.trans (slide_eq he t he.le).symm))
  exact lt_of_le_of_ne h0 hne.symm

theorem height_maps (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times) :
    MapsTo (heightMap (slide ε t)) halfBall halfBall := by
  intro x hx
  obtain ⟨h0, h1⟩ := slide_between he hs ht hx.2
  refine ⟨⟨?_, ?_⟩, h0⟩
  · intro i hi
    have hne : i ≠ 2 := by intro h; subst i; norm_num at hi
    simp [heightMap, hne, hx.1.1 i hi]
  · have h := hx.1.2
    rw [squareSum03] at h ⊢
    norm_num [heightMap]
    exact (add_le_add_right ((sq_le_sq₀ h0 hx.2).mpr h1) _).trans h

theorem height_emb (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times) :
    IsEmb (heightMap (slide ε t)) halfBall halfBall := by
  obtain ⟨g, hg, hl⟩ := slide_inverse he hs ht
  have hc : ContDiff ℝ ∞ (slide ε t) :=
    (slide_smooth ε).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨height_maps he hs ht, .of_contDiff (height_smooth hc), heightMap g,
    ?_, .of_contDiff (height_smooth hg)⟩
  intro x _
  funext i
  by_cases h : i = 2 <;> simp [heightMap, h, hl _]

/-- Isotopy extension for a finite family of compact disks. Motion is
supported inside the ambient interior and off a fixed collar of the
source boundaries. Hirsch, chapter 8, Theorems 1.3 and 1.4. -/
def FaceExtension : Prop :=
  ∀ {ι : Type} [Finite ι] {X : Four} (a : ι → ℝ × V → V),
    (∀ i, SmoothOn (a i) (TrackSpace curved)) →
    (∀ t ∈ Times, ∀ i, IsEmb (fun x => a i (t, x)) curved X.pts) →
    (∀ t ∈ Times, Pairwise (fun i j =>
      Disjoint ((fun x => a i (t, x)) '' curved) ((fun x => a j (t, x)) '' curved))) →
    (∀ t ∈ Times, ∀ i x, x ∈ curved → 0 < x 2 → a i (t, x) ∈ int4 X.pts) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Times, ∀ i x, x ∈ curved → x 2 ≤ δ → a i (t, x) = a i (0, x)) →
    ∃ H : Motion true X.pts (bd4 X.pts), ∀ i x, x ∈ curved → H.last (a i (0, x)) = a i (1, x)

/-- Coordinates on disjoint three-dimensional half-balls. -/
structure HalfBalls (ι : Type) (X : Four) where
  b : ι → V → V
  emb : ∀ i, IsEmb (b i) halfBall X.pts
  disjoint : Pairwise (fun i j => Disjoint (b i '' halfBall) (b j '' halfBall))
  inside : ∀ i x, x ∈ halfBall → 0 < x 2 → b i x ∈ int4 X.pts
  boundary : ∀ i, MapsTo (b i) flat (bd4 X.pts)

namespace HalfBalls

variable {ι : Type} {X : Four} (B : HalfBalls ι X)

def disks (i : ι) := B.b i '' curved

def partialSlide (ε : ℝ) (i : ι) (z : ℝ × V) := B.b i (heightMap (slide ε z.1) z.2)

theorem slide_isotopy [Finite ι] (ext : FaceExtension) (he : 0 < ε) (hs : ε < 1) :
    Isotopic true X.pts (bd4 X.pts) B.disks
      (fun i => B.b i '' (heightMap (slide ε 1) '' curved)) := by
  have hmap (t : ℝ) (ht : t ∈ Times) :
      MapsTo (heightMap (slide ε t)) curved halfBall :=
    fun _ hx => height_maps he hs ht (curved_subset hx)
  have smooth (i : ι) : SmoothOn (B.partialSlide ε i) (TrackSpace curved) :=
    (B.emb i).smooth.comp (.of_contDiff (joint_smooth ε)) (fun z hz => hmap z.1 hz.1 hz.2)
  have emb (t : ℝ) (ht : t ∈ Times) (i : ι) :
      IsEmb (fun x => B.partialSlide ε i (t,x)) curved X.pts :=
    (B.emb i).comp ((height_emb he hs ht).restrict curved_subset (hmap t ht))
  have dis (t : ℝ) (ht : t ∈ Times) : Pairwise (fun i j =>
      Disjoint ((fun x => B.partialSlide ε i (t,x)) '' curved)
        ((fun x => B.partialSlide ε j (t,x)) '' curved)) := by
    intro i j hij
    apply (B.disjoint hij).mono
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hmap t ht hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hmap t ht hx, rfl⟩
  have pos (t : ℝ) (ht : t ∈ Times) (i : ι) (x : V) (hx : x ∈ curved) (hp : 0 < x 2) :
      B.partialSlide ε i (t,x) ∈ int4 X.pts :=
    B.inside i _ (hmap t ht hx) (height_pos he hs ht hp)
  have fix (t : ℝ) (_ht : t ∈ Times) (i : ι) (x : V) (_hx : x ∈ curved) (he' : x 2 ≤ ε) :
      B.partialSlide ε i (t,x) = B.partialSlide ε i (0,x) := by
    simp only [partialSlide, height_fixed he t he', height_start, id_eq]
  obtain ⟨H, hH⟩ := ext _ smooth emb dis pos ⟨ε, he, fix⟩
  refine ⟨H, fun i => ?_⟩
  simp only [disks, image_image]
  apply image_congr
  intro x hx
  simpa only [partialSlide, height_start, id_eq, comp_apply] using hH i x hx

end HalfBalls
end Brunnian.Relative

