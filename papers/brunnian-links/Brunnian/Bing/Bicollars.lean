module

public import Brunnian.Bing.CutCover
public import Brunnian.Bing.Normals
public import Brunnian.Bing.Disks

/-!
# The open cover obtained by cutting along spanning balls

The common open set removes all the closed balls. The other open
sets are disjoint bicollars in the boundary complement. Regular
normal coordinates distinguish the two sides. Neither geometric
input specifies a generator or a fundamental group presentation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function

variable {X : Four} {ι : Type}

def outside (X : Four) (B : ι → Region) : Set X.pts :=
  {x | ∀ i, x.val ∉ B i}

def above (N : Set X.pts) (f : V → ℝ) := {z ∈ N | 0 < f z.val}
def below (N : Set X.pts) (f : V → ℝ) := {z ∈ N | f z.val < 0}

/-- The ordinary disjoint bicollar properties for the open disks in
the complement of the union of their boundary spheres. -/
structure Bicollars (X : Four) (B : ι → Region) (F : ι → V → ℝ)
    (N : ι → Set X.pts) : Prop where
  opened : ∀ i, IsOpen (N i)
  around : ∀ i, ∀ x : X.pts, x.val ∈ B i → x ∈ N i
  apart : Pairwise fun i j => Disjoint (N i) (N j)
  simple : ∀ i, IsSimplyConnected (N i)
  positive : ∀ i, IsPathConnected (above (X := X) (N i) (F i))
  negative : ∀ i, IsPathConnected (below (X := X) (N i) (F i))
  level : ∀ i, ∀ x ∈ N i, F i x.val = 0 ↔ x.val ∈ B i

/-- The elementary complement and tubular neighborhood facts for
disjoint embedded three-disks. The first follows by thickening the
disks to disjoint four-balls and applying ordinary van Kampen. For
the second one may use variable widths over the open disks. -/
structure CutInputs : Prop where
  simple : ∀ {ι : Type} [Finite ι] (X : Four) (b : ι → V → V),
    X.pts = sphere 4 \ ⋃ i, b i '' sphere 2 →
    (∀ i, IsEmb (b i) (disk 3) (sphere 4)) →
    Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)) →
      IsSimplyConnected (outside X (fun i => b i '' disk 3))
  tubular : ∀ {ι : Type} [Finite ι] (X : Four) (b : ι → V → V) (F : ι → V → ℝ),
    X.pts = sphere 4 \ ⋃ i, b i '' sphere 2 →
    (∀ i, IsEmb (b i) (disk 3) (sphere 4)) →
    Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)) →
    (∀ i, Coorients (F i) (b i '' disk 3)) →
      ∃ N, Bicollars X (fun i => b i '' disk 3) F N

namespace Bicollars
variable {B : ι → Region} {F : ι → V → ℝ} {N : ι → Set X.pts}
    (H : Bicollars X B F N)

include H

theorem overlap (i : ι) : outside X B ∩ N i =
    above (X := X) (N i) (F i) ∪ below (X := X) (N i) (F i) := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    have ne : F i x.val ≠ 0 := fun e => hx i ((H.level i x hn).mp e)
    exact ne.lt_or_gt.elim (fun h => Or.inr ⟨hn,h⟩) (fun h => Or.inl ⟨hn,h⟩)
  · intro h
    have q : x ∈ N i ∧ F i x.val ≠ 0 := h.elim
      (fun h => ⟨h.1,h.2.ne'⟩) (fun h => ⟨h.1,h.2.ne⟩)
    refine ⟨fun j hj => ?_,q.1⟩
    by_cases e : i = j
    · subst j;exact q.2 ((H.level i x q.1).mpr hj)
    exact disjoint_left.mp (H.apart e) q.1 (H.around j x hj)

def cover [Finite ι] (simple : IsSimplyConnected (outside X B))
    (closed : ∀ i, IsClosed (B i)) : CutCover X ι where
  U := outside X B
  N := N
  P := fun i => above (X := X) (N i) (F i)
  M := fun i => below (X := X) (N i) (F i)
  openU := by
    have e : outside X B = Subtype.val ⁻¹' (⋃ i, B i)ᶜ := by
      ext x
      simp [outside]
    rw [e]
    exact (isClosed_iUnion_of_finite closed).isOpen_compl.preimage continuous_subtype_val
  openN := H.opened
  simpleU := simple
  simpleN := H.simple
  positive := H.positive
  negative := H.negative
  apart := H.apart
  sides := H.overlap
  opposite := fun _ => disjoint_left.mpr fun _ h k => h.2.not_ge k.2.le
  cover := by
    intro x
    by_cases h : ∀ i, x.val ∉ B i
    · exact Or.inl h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Or.inr ⟨i,H.around i x hi⟩

/-- Every point outside all balls other than i belongs to the
union of the common region and the i-th bicollar. -/
theorem two_sets (i : ι) {x : X.pts} (h : ∀ j, j ≠ i → x.val ∉ B j) :
    x ∈ outside X B ∪ N i := by
  by_cases e : x.val ∈ B i
  · exact Or.inr (H.around i x e)
  exact Or.inl (fun j => by by_cases a : j = i;exact a.symm ▸ e;exact h j a)

end Bicollars
end Brunnian.Bing
