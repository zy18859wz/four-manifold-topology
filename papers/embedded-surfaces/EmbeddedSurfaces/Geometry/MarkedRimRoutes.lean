import EmbeddedSurfaces.Geometry.MarkedAnnulusPaths

/-! Eliminate the based slope and relative homotopy tests for one rim
block from its position, angular degree and access inside a closed annulus. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
open Rim Rim.NormalUpdate RimIncidence Rim.Cutoff Rim.RoofStep

section Lift
variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] (S : C(Cylinder,Y))
    (emb : IsEmbedding S)
def coordinatesOf (f : C(W,Y)) (inside : range f ⊆ range S) : C(W,Cylinder) := by
  let u := fun w => (inside (mem_range_self w)).choose
  have h (w) : S (u w) = f w := (inside (mem_range_self w)).choose_spec
  exact ⟨u,emb.isInducing.continuous_iff.mpr (by simpa only [Function.comp_def,h] using f.continuous)⟩

theorem coordinatesOf_spec (f : C(W,Y)) (inside : range f ⊆ range S) (w : W) :
    S (coordinatesOf S emb f inside w) = f w := (inside (mem_range_self w)).choose_spec

private def liftPath {x y : Cylinder} (p : Path (S x) (S y)) (inside : ∀ t, p t ∈ range S) :
    Path x y := by
  let sub : range p.toContinuousMap ⊆ range S := by rintro _ ⟨t,rfl⟩; exact inside t
  exact ⟨coordinatesOf S emb p.toContinuousMap sub,
    emb.injective ((coordinatesOf_spec S emb _ sub 0).trans p.source),
    emb.injective ((coordinatesOf_spec S emb _ sub 1).trans p.target)⟩

private theorem liftPath_spec {x y : Cylinder} (p : Path (S x) (S y)) (inside : ∀ t, p t ∈ range S) :
    (liftPath S emb p inside).map S.continuous=p :=
  Path.ext (funext fun t => coordinatesOf_spec S emb p.toContinuousMap (by rintro _ ⟨u,rfl⟩; exact inside u) t)

include emb in
private theorem along_trace (K : C(Circle,Cylinder)) (core : C(Circle,Y)) (eqn : S.comp K = core)
    (p : Path (S upper) (core 1)) (pin : ∀ t, p t ∈ range S)
    (degree : (ContinuousMap.id Circle).Homotopy (angular.comp K)) :
    rebase p (onLoops core 1 (toLoop (.mk turn))) =
      onLoops (S.comp (edgeAt 1)) 1 (toLoop (.mk turn)) := by
  subst core
  have ha := liftPath_spec S emb p pin
  have based := based_core K degree (liftPath S emb p pin)
  have eqn := congrArg (onLoops S upper) based
  rw [rebase_naturality,←onLoops_comp,ha] at eqn
  rw [onLoops_comp (edgeAt 1) S 1 _]
  exact eqn

end Lift

section Mark
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
    (S : C(Cylinder,F.surface.carrier)) (emb : IsEmbedding S)
    (contained : range (annulusSource c) ⊆ range S)

def rimCore : C(Circle,F.surface.carrier) :=
  (annulusSource c).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0:ℝ)))

include contained in
theorem rim_inside : range (rimCore c) ⊆ range S := by
  rintro _ ⟨z,rfl⟩
  exact contained ⟨(z,0),rfl⟩

def coreCoordinates : C(Circle,Cylinder) := coordinatesOf S emb (rimCore c) (rim_inside c S contained)

private theorem trans_mem {Y : Type} [TopologicalSpace Y] {x y z : Y} {U : Set Y}
    {a : Path x y} {b : Path y z} (ha : ∀ t, a t ∈ U) (hb : ∀ t, b t ∈ U) (t : unitInterval) :
    (a.trans b) t ∈ U := by
  rw [Path.trans_apply]; split_ifs
  · apply ha
  · apply hb

include contained in
theorem source_reference_inside (θ : Circle) (a : Path (S upper) (entry c s θ))
    (ha : ∀ t, a t ∈ range S) (t : unitInterval) : sourceReference c s θ a t ∈ range S := by
  apply trans_mem (trans_mem ha (fun v => contained ⟨_,rfl⟩)) _ t
  intro v
  exact contained ⟨_,rfl⟩

/-- The exact signed based source slope follows from the angular degree in
the marked cylinder. Every access staying in that cylinder is allowed. -/
theorem slope (θ : Circle) (a : Path (S upper) (entry c s θ)) (ha : ∀ t, a t ∈ range S)
    (degree : (ContinuousMap.id Circle).Homotopy (angular.comp (coreCoordinates c S emb contained))) :
    sourceSlope c s θ a = onLoops (S.comp (edgeAt 1)) 1 (toLoop (.mk turn)) := by
  exact along_trace S emb (coreCoordinates c S emb contained) (rimCore c)
    (ContinuousMap.ext (coordinatesOf_spec S emb _ _)) (sourceReference c s θ a)
    (source_reference_inside c s S contained θ a ha) degree

include emb contained in
/-- Correct the outgoing access by a loop on the *physical* lower edge
of the marked strip. Any additional avoidance set can be intersected with
the allowed region. The incident crossing segment and its upper whisker
are the original ones. -/
theorem replace_tail (θ : Circle) (a : Path (S upper) (entry c s θ))
    (b : Path (exitPoint c s θ) (S lower)) (ref : Path (S upper) (S lower))
    (ha : ∀ t, a t ∈ range S) (hb : ∀ t, b t ∈ range S) (hr : ∀ t, ref t ∈ range S)
    (allowed : Set F.surface.carrier) (old : ∀ t, b t ∈ allowed)
    (lower_allowed : ∀ z : Circle, S (z,0) ∈ allowed) :
    ∃ b' : Path (exitPoint c s θ) (S lower), (∀ t, b' t ∈ allowed ∩ range S) ∧
      (route c s θ a b').Homotopic ref := by
  let p := route c s θ a b
  have pin (t) : p t ∈ range S := trans_mem ha (trans_mem (fun v => contained ⟨_,rfl⟩) hb) t
  let u := liftPath S emb p pin
  let v := liftPath S emb ref hr
  let δ := endCorrection u v
  let d := δ.map S.continuous
  refine ⟨b.trans d,trans_mem (fun t => ⟨old t,hb t⟩) (fun t => ⟨lower_allowed _,mem_range_self _⟩),?_⟩
  have h := ((correct_end u v).map S)
  rw [Path.map_trans,show u.map S.continuous=p from liftPath_spec S emb p pin,
    show v.map S.continuous=ref from liftPath_spec S emb ref hr] at h
  apply Path.Homotopic.Quotient.eq.mp
  have eqn := Path.Homotopic.Quotient.eq.mpr h
  simpa only [p,route,d,δ,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc] using eqn

end Mark
end EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
#print axioms EmbeddedSurfaces.Geometry.MarkedAnnulusPaths.slope
#print axioms EmbeddedSurfaces.Geometry.MarkedAnnulusPaths.replace_tail
