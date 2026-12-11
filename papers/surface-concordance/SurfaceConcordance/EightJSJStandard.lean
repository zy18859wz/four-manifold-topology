import SurfaceConcordance.EightJSJOpen

/-! Classical inputs for compact Seifert pieces. All the statements
are independent of the graph construction. See docs/JSJVIII.md. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X ι : Type} [TopologicalSpace X] {P K : Set X}

/-- For each seam a *common* torus parametrization pulls the two
partitions back to the two coordinate foliations, in the stated order.
No choice of fibration on other pieces of a competitor is prescribed. -/
def CoordinateFibers (t : ι → C(Tor,X)) (r : Setoid ↥P) (s : Setoid ↥K) : Prop :=
  ∀ i, ∃ (l : Tor → ↥P) (k : Tor → ↥K),
    (∀ z,(l z).val = t i z) ∧ (∀ z,(k z).val = t i z) ∧
    (∀ z w,r.r (l z) (l w) ↔ z.1 = w.1) ∧ (∀ z w,s.r (k z) (k w) ↔ z.2 = w.2)

end SurfaceConcordance.GraphBuild.Cut
namespace SurfaceConcordance.External
open Set Topology GraphBuild GraphBuild.Cut GraphBuild.Cyclic
open scoped Classical

variable {X ι : Type} [TopologicalSpace X]

/-- Invariance of domain, followed by 3-dimensional smoothing of the
two compact regions with bicollared common boundary. -/
axiom bicollar_regions [T2Space X] [CompactSpace X] [Fintype ι] (o : ClosedOriented 3 X)
    {P K : Set X} {t : ι → C(Tor,X)} (h : TwoRegions P K t) :
    OrientedBody ↥P (Subtype.val ⁻¹' K) ∧ OrientedBody ↥K (Subtype.val ⁻¹' P)

/-- Raymond's local slice theorem, for an effective action with
possible stabilizer of order two. -/
axiom raymond_slices [T2Space X] [CompactSpace X] [ConnectedSpace X] {B : Set X} (m : OrientedBody X B)
    (s : Spin X) (free : ∃ p, ∀ a,s.act (a,p) = p → a = 0) (x : X) :
    FiberAt s.orbitRel x (if s.act (Band.half,x) = x then 2 else 1)

/-- Hatcher 2.3, the product with two torus boundaries. -/
axiom torus_interval_seifert [T2Space X] [CompactSpace X] (e : X ≃ₜ (Tor × I)) (r : Setoid X) (h : Seifert r) :
    Nonempty (Quotient r ≃ₜ Klein.Ann) ∧ ∀ x n,FiberAt r x n → n = 1

/-- Corollary of classification of orientable compact surfaces. -/
axiom punctured_genus_annulus [T2Space X] [CompactSpace X] {g : ℕ} (h : TwicePunctured X g)
    (e : X ≃ₜ Klein.Ann) : g = 0

/-- AFW 1.5.2 and 1.6.2. Only the sufficient direction and only the
lower bound on the size of a competing admissible system. Parallel-edge
case, with at least two edges, no product vertex, and coordinate fibers. -/
axiom afw_card_bound [T2Space X] [CompactSpace X] [ConnectedSpace X] [Fintype ι]
    (o : ClosedOriented 3 X) (a : HasContractibleCover X)
    {P K : Set X} {t : ι → C(Tor,X)} (h : TwoRegions P K t)
    (inc : IncompressibleSystem t) (large : 2 ≤ Fintype.card ι)
    (np : ¬ Nonempty (↥P ≃ₜ (Tor × I))) (nk : ¬ Nonempty (↥K ≃ₜ (Tor × I)))
    {r : Setoid ↥P} {s : Setoid ↥K} (hr : Seifert r) (hs : Seifert s)
    (cr : CoordinateFibers t r s) (J : Type) [Fintype J] (u : J → C(Tor,X))
    (ok : Admissible u) : Fintype.card ι ≤ Fintype.card J

end SurfaceConcordance.External
