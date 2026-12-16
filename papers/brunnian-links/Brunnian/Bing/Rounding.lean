module

public import Brunnian.Bing.Supports

/-!
# The rounded Bing pattern in product coordinates

Each spanning region retains its entire intersection with the solid
axis tube. Each rounded surface agrees with the piecewise pattern on
a neighborhood of the protected crossings. Its expression in the
product chart can be transported into any parametrized companion tube.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Rounding
open Set Function Real KnotUnits

variable {P : Parameters} {D : Disks} (R : Rounding P D)

def body (i : Fin 2) : Region := (R.H i).last '' P.raw D i
def surface (i : Fin 2) : Region := (R.H i).last '' P.rim D i
def pattern (i : Fin 2) : Region := Round.ki '' R.surface i

/-- The Bing double in the companion tube, with the specified radii,
angle, pair of disks and local roundings. -/
def double {M : Four} (K : Tubed M) (i : Fin 2) : Region := K.tube '' R.pattern i

theorem body_sub (i : Fin 2) : R.body i ⊆ meridianSphere (P.θ i) :=
  (image_mono (P.raw_in D i)).trans ((R.H i).top sdiff_subset).maps.image_subset

theorem surface_sub (i : Fin 2) : R.surface i ⊆ R.body i := image_mono (P.rim_in D i)

theorem body_unchanged (i : Fin 2) {x : V} (hx : x ∈ Round.h '' handle) :
    x ∈ R.body i ↔ x ∈ P.raw D i :=
  unchanged (R.H i) (P.raw_in D i)
    (fun h => disjoint_left.mp (R.support.axis i) (subset_closure h) hx)

theorem surface_unchanged (i : Fin 2) {x : V} (hx : x ∉ closure (R.U i)) :
    x ∈ R.surface i ↔ x ∈ P.rim D i :=
  unchanged (R.H i) ((P.rim_in D i).trans (P.raw_in D i)) (fun h => hx (subset_closure h))

theorem clear (face : bd4 cap = seam) (i : Fin 2) :
    Disjoint (R.surface i) (Round.h '' handle) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp (P.rim_clear D i face)
    ((R.surface_unchanged i (fun h => disjoint_left.mp (R.support.axis i) h hy)).mp hx) hy

theorem surface_inside (face : bd4 cap = seam) (i : Fin 2) :
    R.surface i ⊆ Round.k '' int4 cap := by
  intro x hx
  by_contra h
  have he : x ∈ sphere 4 \ Round.k '' int4 cap := ⟨(R.body_sub i (R.surface_sub i hx)).1,h⟩
  exact disjoint_left.mp (R.clear face i) hx ((Round.handle_cut face).image.ge he)

theorem pattern_inside (face : bd4 cap = seam) (i : Fin 2) : R.pattern i ⊆ int4 cap := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,rfl⟩ := R.surface_inside face i hx
  rwa [Round.ki_k (inside_subset hp)]

theorem pattern_image (face : bd4 cap = seam) (i : Fin 2) :
    Round.k '' R.pattern i = R.surface i := by
  have he : EqOn (Round.k ∘ Round.ki) id (R.surface i) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := R.surface_inside face i hx
    rw [comp_apply,Round.ki_k (inside_subset hp)]
    rfl
  rw [pattern,← image_comp,image_congr he,image_id]

theorem pattern_unchanged (face : bd4 cap = seam) (i : Fin 2) {x : V}
    (hx : x ∈ cap) (hu : Round.k x ∉ closure (R.U i)) :
    x ∈ R.pattern i ↔ x ∈ P.pattern D i := by
  have eq : Round.k x ∈ Round.k '' R.pattern i ↔
      Round.k x ∈ Round.k '' P.pattern D i := by
    rw [R.pattern_image face,P.pattern_image]
    exact R.surface_unchanged i hu
  have mem {A : Region} (h : A ⊆ int4 cap) : Round.k x ∈ Round.k '' A ↔ x ∈ A := by
    refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,he⟩
    exact Round.k_emb.inj (inside_subset (h hy)) hx he ▸ hy
  exact (mem (R.pattern_inside face i)).symm.trans (eq.trans (mem (P.pattern_inside D i face)))

theorem clasp (face : bd4 cap = seam) {s : ℝ} (hs : s^2 = 1) {p : V} (hp : p ∈ sphere 1) :
    Clasp R.pattern (P.tubePoint D s p) (P.sheetPoint D s p) s := by
  have raw := P.clasp D hs hp
  have sub : P.crossing D s ⊆ P.guard D := by
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  have same (i : Fin 2) {x : V} (hx : x ∈ P.pattern D i)
      (hg : Round.k x ∈ P.crossing D s) : x ∈ R.pattern i :=
    (R.pattern_unchanged face i (inside_subset (P.pattern_inside D i face hx))
      (fun h => disjoint_left.mp (R.support.clasp i) h (sub hg))).mpr hx
  exact ⟨same 0 raw.tube (Or.inl ⟨p,hp,rfl⟩),same 1 raw.sheet (Or.inr ⟨p,hp,rfl⟩),
    raw.base,raw.abscissa,raw.overUnder⟩

theorem disjoint : Pairwise fun i j => Disjoint (R.body i) (R.body j) := by
  have sub (i : Fin 2) : R.body i ⊆ P.raw D i ∪ closure (R.U i) :=
    (moved_subset (R.H i) (P.raw_in D i)).trans (union_subset_union_right _ subset_closure)
  exact fun i j hij => (R.support.apart hij).mono (sub i) (sub j)

theorem parametrizations (S : EndSchoenflies) (M : SmoothingThree)
    (face : edge 3 (disk 3) = sphere 2) :
    ∃ b : Fin 2 → V → V, (∀ i, IsEmb (b i) (disk 3) (sphere 4)) ∧
      (∀ i, b i '' disk 3 = R.body i) ∧ ∀ i, b i '' sphere 2 = R.surface i := by
  choose b hb he hf using fun i => (R.rounded i).ball (P.attached D i) S M face
  exact ⟨b,fun i => (hb i).restrict Subset.rfl (fun _ hx => ((hb i).maps hx).1),he,hf⟩

theorem unlink (S : EndSchoenflies) (M : SmoothingThree)
    (face : edge 3 (disk 3) = sphere 2) : Spanned R.surface (sphere 4) := by
  obtain ⟨b,hb,he,hf⟩ := R.parametrizations S M face
  exact ⟨b,hb,fun i j hij => by simpa only [he] using R.disjoint hij,hf⟩

end Brunnian.Bing.Rounding
