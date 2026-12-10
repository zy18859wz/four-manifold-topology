import EmbeddedSurfaces.Geometry.RimRadial

/-! Finite ordered strings of actual framed crossings joined by arbitrary paths
in the open complement of the replaced closed surface. -/

noncomputable section
open Set Function Topology Manifold CategoryTheory
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim
open OAI.AlgebraicTopology.VanKampen LongitudeInsertion

namespace FramedTube
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)

/-- Coordinates of the product piece in the full surface complement. -/
def includeProduct : C(Y k, OpenComplement (c.replaceMap k)) :=
  ⟨fun p => (c.insideHomeomorph k p).val, continuous_subtype_val.comp (c.insideHomeomorph k).continuous⟩

private abbrev inc := FundamentalGroupoid.map (includeProduct (k := k) c)

private abbrev ambientPoint (p : Circle × RimShell.Shell s.radius) :=
  FundamentalGroupoid.mk (includeProduct (k := k) c (overlapInclusion (s := s) p))

/-- A crossing records a direction, a reference basing of the longitude, and
the connector actually used in the insertion. -/
inductive Crossing (s : Cutoff k)
  | forward {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (reference connector : Arrow (endPoint (s := s) z) q)
  | backward {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (reference : Arrow (endPoint (s := s) z) q) (connector : Arrow (startPoint (s := s) z) q)

namespace Crossing

variable (e : Crossing s)

def first : Circle × RimShell.Shell s.radius :=
  match e with
  | .forward z _ _ => startPoint z
  | .backward z _ _ => endPoint z

def last : Circle × RimShell.Shell s.radius :=
  match e with
  | .forward z _ _ => endPoint z
  | .backward z _ _ => startPoint z

def base : Circle × RimShell.Shell s.radius :=
  match e with
  | .forward (q := q) .. | .backward (q := q) .. => q

def positive : Bool := match e with | .forward .. => true | .backward .. => false

def old : ambientPoint c e.first ⟶ ambientPoint c e.last :=
  match e with
  | .forward z _ _ => (inc c).map (oldClass (s := s) z)
  | .backward z _ _ => (inc c).map (oldClass (s := s) z).symm

def new_ : ambientPoint c e.first ⟶ ambientPoint c e.last :=
  match e with
  | .forward z _ _ => (inc c).map (T.newClass z)
  | .backward z _ _ => (inc c).map (T.newClass z).symm

def connector : ambientPoint c e.last ⟶ ambientPoint c e.base :=
  match e with
  | .forward _ _ b => (inc c).map (b.map (overlapInclusion (s := s)))
  | .backward _ _ b => (inc c).map (b.map (overlapInclusion (s := s)))

def longitude : ambientPoint c e.base ⟶ ambientPoint c e.base :=
  match e with
  | .forward z r _ | .backward z r _ => (inc c).map (T.longitudeAt z r)

private theorem map_insertion {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (A : FundamentalGroupoid Z ⥤ FundamentalGroupoid W) {x y t : FundamentalGroupoid Z}
    (p q : x ⟶ y) (b : y ⟶ t) (l : t ⟶ t) (h : q = p ≫ based b l) :
    A.map q = A.map p ≫ based (A.map b) (A.map l) := by
  rw [h]
  simp only [based, Functor.map_comp, Functor.map_inv]

/-- The geometrically constructed crossing in the ambient four-manifold is
the old segment with the appropriately signed framed longitude inserted. -/
theorem insertion : e.new_ T c = e.old c ≫ based (e.connector c) (signed e.positive (e.longitude T c)) := by
  cases e with
  | forward z r b =>
    exact map_insertion (inc c) _ _ _ _ (T.positive_insertion z r b)
  | backward z r b =>
    have h := map_insertion (inc c (k := k)) _ _ _ _ (T.negative_insertion z r b)
    rw [reverse_eq_inv (T.longitudeAt z r), Functor.map_inv] at h
    exact h

end Crossing

/-- The leading path at each crossing and the terminal path are unchanged
exterior segments. Each new crossing traverses the actual framed tubular
parallel, with the sign specified by that event. -/
inductive Itinerary (c : Coordinates F) (s : Cutoff k) :
    FundamentalGroupoid (OpenComplement (c.replaceMap k)) →
    FundamentalGroupoid (OpenComplement (c.replaceMap k)) → Type
  | finish {x y} (tail : x ⟶ y) : Itinerary c s x y
  | next {x y} (event : Crossing s) (lead : x ⟶ ambientPoint c event.first)
      (rest : Itinerary c s (ambientPoint c event.last) y) : Itinerary c s x y

namespace Itinerary
variable {c}

def actual {x y} : Itinerary c s x y → (x ⟶ y)
  | .finish tail => tail
  | .next e lead rest => lead ≫ e.new_ T c ≫ actual rest

def recorded {x y} : Itinerary c s x y → CrossingPath (OpenComplement (c.replaceMap k)) x y
  | .finish tail => .finish tail
  | .next e lead rest => .cross (lead ≫ e.old c) (e.connector c) (e.longitude T c) e.positive (recorded rest)

theorem actual_eq_modified {x y} (w : Itinerary c s x y) : w.actual T = (w.recorded T).modified := by
  induction w with
  | finish tail => rfl
  | next e lead rest ih => simp only [actual,recorded,CrossingPath.modified,e.insertion T c,Category.assoc,ih]

/-- The original prefixes determine the order and the basing of every signed
longitude for a finite string of framed geometric crossings. -/
theorem ordered {x y b} (w : Itinerary c s x y) (pre : b ⟶ x) :
    pre ≫ w.actual T = (w.recorded T).corrections pre ≫ pre ≫ (w.recorded T).original := by
  rw [w.actual_eq_modified T]
  exact (w.recorded T).ordered_insertion pre

end Itinerary
end FramedTube
end EmbeddedSurfaces.Geometry.Rim
