module

public import Brunnian.Geometry.Fundamental
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Surgery diagrams

A framing is carried by the actual parametrization of the solid tube. The
outside diffeomorphism has a specified value on every seam. The very same
diagram read backwards describes ordinary surgery on a sphere link.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

abbrev Zed := Multiplicative ℤ
def zGen : Zed := Multiplicative.ofAdd 1

/-- The representative is allowed either orientation and any path to the
basepoint. In handle coordinates the core is the circle on axes 0 and 1. -/
def Represents (X : Four) (u : V → V) (x : X.π) : Prop :=
  ∃ (C : Body 1) (i : Emb C X) (e : Zed ≃* C.π),
    C.pts = sphere 1 ∧ i.f = u ∧ i.π (e zGen) = x

theorem Represents.map {X Y : Four} {u : V → V} {x : X.π}
    (h : Represents X u x) (j : Emb X Y) : Represents Y (j.f ∘ u) (j.π x) := by
  obtain ⟨C, i, e, hC, rfl, rfl⟩ := h
  exact ⟨C, j.comp i, e, hC, rfl, rfl⟩

variable {ι κ : Type}

/-- Disjoint parametrized tubes wholly in the intrinsic interior. -/
structure Tubes (H X : Region) (u : ι → V → V) : Prop where
  emb : ∀ i, IsEmb (u i) H (int4 X)
  disjoint : Pairwise (fun i j => Disjoint (u i '' H) (u j '' H))

def drill (H X : Region) (u : ι → V → V) : Region := X \ ⋃ i, u i '' int4 H

theorem mem_drill {H X : Region} {u : ι → V → V} {x : V} :
    x ∈ drill H X u ↔ x ∈ X ∧ ∀ i, x ∉ u i '' int4 H := by
  simp [drill]

theorem drill_subset {H X : Region} {u : ι → V → V} : drill H X u ⊆ X := sdiff_subset

theorem Tubes.reindex {H X : Region} {u : ι → V → V} (h : Tubes H X u)
    {a : κ → ι} (ha : Injective a) : Tubes H X (u ∘ a) :=
  ⟨fun i => h.emb (a i), fun _ _ hne => h.disjoint (ha.ne hne)⟩

theorem Tubes.subfamily {H X : Region} {u : ι → V → V} (h : Tubes H X u)
    (S : Set ι) : Tubes H X (fun i : S => u i) :=
  h.reindex Subtype.val_injective

theorem Tubes.maps {H X : Region} {u : ι → V → V} (h : Tubes H X u) (i : ι) :
    MapsTo (u i) H X := fun _ hx => inside_subset ((h.emb i).maps hx)

theorem Tubes.omitted {H X : Region} {u : ι → V → V} (h : Tubes H X u)
    {S : Set ι} {i : ι} (hi : i ∉ S) : u i '' H ⊆ drill H X (fun j : S => u j) := by
  intro x hx
  refine mem_drill.mpr ⟨(h.maps i).image_subset hx, fun j hj => ?_⟩
  have hne : i ≠ j.val := fun e => hi (e.symm ▸ j.property)
  exact disjoint_left.mp (h.disjoint hne) hx ((image_mono inside_subset) hj)

/-- Simultaneous surgery on the framed circles u. The v tubes carry the
belt spheres. Reversing the diagram attaches copies of H to a link exterior. -/
structure CircleSurgery (X Y : Region) (u v : ι → V → V) (p : V → V) : Prop where
  old : Tubes handle X u
  new : Tubes cap Y v
  outside : IsDiff p (drill handle X u) (drill cap Y v)
  seamEq : ∀ i z, z ∈ seam → p (u i z) = v i z

/-- A single framed circle. -/
def Surgery (X Y : Region) (u v p : V → V) : Prop :=
  CircleSurgery X Y (fun _ : Unit => u) (fun _ => v) p

@[simp] theorem drill_single (H X : Region) (u : V → V) :
    drill H X (fun _ : Unit => u) = X \ u '' int4 H := by
  ext x
  simp [mem_drill]

theorem Surgery.outside {X Y : Region} {u v p : V → V} (s : Surgery X Y u v p) :
    IsDiff p (X \ u '' int4 handle) (Y \ v '' int4 cap) := by
  simpa only [drill_single] using CircleSurgery.outside s

theorem Surgery.emb {X Y : Region} {u v p : V → V} (s : Surgery X Y u v p) :
    IsEmb u handle (int4 X) := CircleSurgery.old s |>.emb ()

theorem Surgery.beltTube {X Y : Region} {u v p : V → V} (s : Surgery X Y u v p) :
    IsEmb v cap (int4 Y) := CircleSurgery.new s |>.emb ()

def Spanned (L : ι → Region) (X : Region) : Prop :=
  ∃ b : ι → V → V, (∀ i, IsEmb (b i) (disk 3) X) ∧
    Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)) ∧
    ∀ i, b i '' sphere 2 = L i

end Brunnian
