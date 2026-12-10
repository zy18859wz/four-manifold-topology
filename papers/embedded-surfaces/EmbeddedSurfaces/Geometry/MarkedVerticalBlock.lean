import EmbeddedSurfaces.Geometry.MarkedRimRoutes
import EmbeddedSurfaces.Geometry.RimBlockFromTube

/-! Transport continuous access paths of a marked smooth annulus into a
physical rim block. The based slope and relative crossing are conclusions.
The upper and lower ends and the sign of the transverse axis are fixed. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
open Rim RimIncidence Rim.Cutoff Rim.RoofStep Rim.NormalUpdate
def mid (d : ℝ) (C : C(Rim.Annulus,Cylinder)) : Set Cylinder := C '' (univ ×ˢ Ioo (-d) d)
def circleAt (C : C(Rim.Annulus,Cylinder)) : C(Circle,Cylinder) :=
  C.comp ((ContinuousMap.id _).prodMk (.const _ (0:ℝ)))

/-- Two markings of the same annular chart, in the smooth surface and
in the fixed closed topological strip. Access is expressed entirely in
the latter and can be transported to any ambient surgery realization. -/
structure Realization {Y : Type} [TopologicalSpace Y] [ChartedSpace (Euclid 2) Y]
    (S : C(Cylinder,Y)) (d : ℝ) where
  chart : PartialDiffeomorph (𝓡 2) annulusModel Y Annulus ∞
  onto : chart.target=univ
  coord : C(Annulus,Cylinder)
  trace : ∀ q, chart.symm q=S (coord q)
  thin : ∀ q, ((coord q).2:ℝ) ∈ Ioo (1/3:ℝ) (2/3)
  degree : (ContinuousMap.id Circle).Homotopy (angular.comp (circleAt coord))
  enter : JoinedIn (mid d coord)ᶜ upper (coord (1,-d))
  leave : JoinedIn (mid d coord)ᶜ (coord (1,d)) lower

variable {X : ClosedOriented 4} {F : SurfaceIn X} {k : LongArc}
    (s : Cutoff k) (S : C(Cylinder,F.surface.carrier)) (emb : IsEmbedding S)
    (M : Realization S s.d) (c : Coordinates F) (chartEq : c.annulus=M.chart)
include chartEq in
theorem outside_access {x : F.surface.carrier}
    (miss : ∀ z : Cylinder, (z.2:ℝ)∈Ioo (1/3:ℝ) (2/3) → S z ≠ x) : x∈access c s := by
  intro hx
  exact False.elim (miss (M.coord (c.annulus x)) (M.thin _) (by
    rw [←M.trace,←chartEq]; exact c.annulus.left_inv hx))

include chartEq emb in
theorem in_access (z : Cylinder) (hz : z ∉ mid s.d M.coord) : S z ∈ access c s := by
  intro hx
  by_contra! h
  let q := c.annulus (S z)
  have eqn : S (M.coord q)=S z := by rw [←M.trace,←chartEq]; exact c.annulus.left_inv hx
  exact hz ⟨q,⟨mem_univ _,abs_lt.mp h⟩,emb.injective eqn⟩

private theorem stay {Y : Type} [TopologicalSpace Y] {u v w : Y} {P : Set Y}
    {a : Path u v} {b : Path v w} (h : ∀ t, a t∈P) (k : ∀ t,b t∈P) (t : unitInterval) : a.trans b t∈P := by
  rw [Path.trans_apply]; split_ifs <;> first | apply h | apply k

include chartEq emb in
theorem marked_routes (ref : Path (S upper) (S lower)) (support : ∀ t,ref t∈range S) :
    ∃ (a : Path (S upper) (entry c s 1)) (b : Path (exitPoint c s 1) (S lower)),
      (∀ t, a t∈access c s ∩ range S) ∧ (∀ t, b t∈access c s ∩ range S) ∧
      (route c s 1 a b).Homotopic ref ∧ (∀ t,route c s 1 a b t∈range S) ∧
      sourceSlope c s 1 a=onLoops (S.comp (edgeAt 1)) 1 (toLoop (.mk turn)) := by
  have geom (q) : c.annulus.symm q=S (M.coord q) := chartEq ▸ M.trace q
  have cont : range (annulusSource c)⊆range S := by rintro _ ⟨q,rfl⟩; exact ⟨_,(geom q).symm⟩
  obtain ⟨α,hα⟩ := M.enter
  obtain ⟨β,hβ⟩ := M.leave
  let a := (α.map S.continuous).cast rfl (geom (1,-s.d))
  let b := (β.map S.continuous).cast (geom (1,s.d)) rfl
  have ha (t) : a t∈access c s ∩ range S :=
    ⟨in_access s S emb M c chartEq _ (hα t),mem_range_self _⟩
  have hb (t) : b t∈access c s ∩ range S :=
    ⟨in_access s S emb M c chartEq _ (hβ t),mem_range_self _⟩
  have low (z : Circle) : S (z,0)∈access c s := by
    apply in_access s S emb M c chartEq
    rintro ⟨q,_,eqn⟩
    have h := (M.thin q).1
    rw [eqn] at h; norm_num at h
  obtain ⟨b',hb',hom⟩ := replace_tail c s S emb cont 1 a b ref (fun t => (ha t).2) (fun t => (hb t).2)
    support (access c s) (fun t => (hb t).1) low
  refine ⟨a,b',ha,hb',hom,stay (fun t => (ha t).2) (stay (fun t => cont ⟨_,rfl⟩) (fun t => (hb' t).2)),?_⟩
  have deg : coreCoordinates c S emb cont=circleAt M.coord := by
    apply ContinuousMap.ext; intro x
    apply emb.injective
    exact (coordinatesOf_spec S emb _ _ x).trans (geom (x,0))
  apply slope c s S emb cont 1 a (fun t => (ha t).2)
  rw [deg]
  exact M.degree
include chartEq emb in
theorem marked_endpoints {x y : F.surface.carrier} (top : S upper=x) (bot : S lower=y)
    (ref : Path x y) (support : ∀ t,ref t∈range S) :
    ∃ (a : Path x (entry c s 1)) (b : Path (exitPoint c s 1) y),
      (∀ t, a t∈access c s ∩ range S) ∧ (∀ t, b t∈access c s ∩ range S) ∧
      (route c s 1 a b).Homotopic ref ∧ (∀ t,route c s 1 a b t∈range S) ∧
      sourceSlope c s 1 a=Seed.HorizontalBank.castGroup top (onLoops (S.comp (edgeAt 1)) 1 (toLoop (.mk turn))) := by
  subst x; subst y
  exact marked_routes s S emb M c chartEq ref support

end EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
#print axioms EmbeddedSurfaces.Geometry.MarkedAnnulusPaths.marked_routes
