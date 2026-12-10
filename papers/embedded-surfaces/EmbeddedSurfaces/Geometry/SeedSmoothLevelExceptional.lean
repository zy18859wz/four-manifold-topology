import EmbeddedSurfaces.Geometry.SeedPhysicalVerticalMarks
import EmbeddedSurfaces.Geometry.SeedSmoothLevelWhisker

/-! The second crossing with its based exceptional access, for every
ambient realization of the given polynomial parameter surface. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace EmbeddedSurfaces.Geometry.Seed.VerticalWhisker
open Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base Seed.level Seed.profile Seed.surface
variable (r : ℕ) {X : ClosedOriented 4}
local notation "g₀" => 2*r+1
private abbrev packed (orientation : Orientation 2 (surface g₀)) (embedding : surface g₀ → X.carrier)
    (smooth : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ embedding) : SurfaceIn X where
  surface := orientedSurface g₀ orientation
  parametrization := embedding
  embedded := smooth
local notation "J" => strip (show 0<g₀ by omega) (VerticalAnnuli.second r) oddAngle
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "P" => ((OddPeripheralMarks.exceptionalAccess r).map (Horizontal.upper g₀).continuous)
local notation "Q" => ((OddPeripheralMarks.exceptionalAccess r).map (Horizontal.lower g₀).continuous)
local notation "q₀" => south g₀

theorem exceptional_routes {o : Orientation 2 (surface g₀)} {f : surface g₀ → X.carrier}
    {e : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f} {k : LongArc} (s : Cutoff k) (M : Realization J s.d) (c : Coordinates (packed r o f e))
    (eqn : c.annulus=M.chart) :
    ∃ (a : Path (up q₀) (entry c s 1)) (b : Path (exitPoint c s 1) (lo q₀)),
      (∀ t,a t∈access c s) ∧ (∀ t,b t∈access c s) ∧
      (∀ t, route c s 1 a b t∈range J ∪ range up ∪ range lo) ∧
      Path.Homotopic.Quotient.mk (OddMarkedRoute.route r)=.mk (route c s 1 a b) ∧
      sourceSlope c s 1 a=onLoops up q₀ (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r)) := by
  have hg : 0<g₀ := by omega
  have dsupp (t : unitInterval) : OddAccess.down r t∈range J := ⟨(1,unitInterval.symm t),second_fiber r t⟩
  obtain ⟨a,b,ha,hb,hom,_,core⟩ := marked_endpoints (F:=packed r o f e) s J (strip_embedding hg (VerticalAnnuli.second r) oddAngle) M c eqn (x:=up (OddAccess.q₂ r).val) (y:=lo (OddAccess.q₂ r).val)
    (odd_start r) (second_bot r) (OddAccess.down r) dsupp
  have hu (x) := outside_access (F:=packed r o f e) s J M c eqn (x:=up x)
    (fun z hz => (strip_pages hg (VerticalAnnuli.second r) oddAngle z hz x).1)
  have hv (x) := outside_access (F:=packed r o f e) s J M c eqn (x:=lo x)
    (fun z hz => (strip_pages hg (VerticalAnnuli.second r) oddAngle z hz x).2)
  refine ⟨(P).trans a,b.trans (Q).symm,stay (a:=P) (b:=a) (fun _ => hu _) (fun v => (ha v).1),
    stay (a:=b) (b:=(Q).symm) (fun v => (hb v).1) (fun _ => hv _),?_,?_,?_⟩
  · refine route_stay c s P 1 a b (Q).symm (fun _ => Or.inl (Or.inr (mem_range_self _))) (fun v => Or.inl (Or.inl (ha v).2)) ?_
      (fun v => Or.inl (Or.inl (hb v).2)) (fun _ => Or.inr (mem_range_self _))
    intro t
    exact Or.inl (Or.inl ⟨_,(eqn ▸ M.trace _).symm⟩)
  · rw [second_route,route_class c s P 1 a b (Q).symm]
    rw [Path.Homotopic.Quotient.eq.mpr hom]
    simp only [Path.Homotopic.Quotient.mk_trans]
  · exact (slope c s P 1 a).trans ((congrArg (rebase P) core).trans (exceptional_word (g:=2*r+1) r))
end EmbeddedSurfaces.Geometry.Seed.VerticalWhisker
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalWhisker.exceptional_routes
