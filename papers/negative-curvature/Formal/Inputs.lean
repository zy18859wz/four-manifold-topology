module

public import Formal.Axis
public import Formal.Torelli
public import Formal.Tube
public import Formal.Infinity

@[expose] public section
noncomputable section
namespace Niu

/-!
Natural geometric hypotheses. No group of mapping classes, lifted implant,
infinite cancellation, displacement bound for a lift, or section occurs
among the inputs. The first interface is proved in Formal.Universal.
-/
open scoped Manifold ContDiff Bundle
open Topology Filter
local notation "JM" => 𝓘(ℝ, Euc4)
local notation "JU" => 𝓘(ℝ, Strip)

/-- Mathlib composes loops right to left. A lifted loop ends at the
inverse deck translate of its starting point in our left-action convention. -/
def Marked {M X : Type} [TopologicalSpace M] [TopologicalSpace X] (q : M)
    (d : Deck (FundamentalGroup M q) M X) : Prop :=
  ∃ x : X, d.p x = q ∧ ∀ (l : Path q q) (b : C(unitInterval, X)),
    b 0 = x → (∀ t, d.p (b t) = l t) →
    b 1 = d.ρ (FundamentalGroup.fromPath ⟦l⟧)⁻¹ x

/-- E1. The marked covering interface, now a theorem in Formal.Universal. -/
structure E1 : Prop where
  cover : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Euc4 M] (q : M),
    ∃ (X : Type) (_ : TopologicalSpace X) (d : Deck (FundamentalGroup M q) M X), Marked q d

abbrev metricTopology {X : Type} (m : MetricSpace X) : TopologicalSpace X :=
  letI := m
  inferInstance

/-- The metric distance is locally that of the given Riemannian metric,
and realizes distances by segments. This specifies the lifted length metric. -/
structure LiftedMetric {M X : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold JM ∞ M] [MetricSpace X] (m : SmoothMetric M) (p : X → M) : Prop where
  locally :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace JM x) :=
      ⟨m.toRiemannianMetric⟩
    ∀ x : X, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      edist y z = Manifold.riemannianEDist JM (p y) (p z)
  segments : ∀ x y : X, ∃ c : unitInterval → X, c 0 = x ∧ c 1 = y ∧
    ∀ s t, dist (c s) (c t) = dist x y * |(s:ℝ) - t|

/-- The domain for each separate E2 statement on the lifted metric. -/
def OnLifted (P : ∀ {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X],
    Deck G M X → Prop) : Prop :=
  ∀ {G M X : Type} [Group G] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold JM ∞ M] [MetricSpace X]
    (m : SmoothMetric M), NegativeSectional m → ∀ d : Deck G M X,
    LiftedMetric m d.p → P d

def CocompactDeck {G X : Type} [Group G] [TopologicalSpace X] (ρ : G →* (X ≃ₜ X)) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ y, ∃ g : G, ∃ x ∈ K, ρ g x = y

/-- A point between two endpoints is determined by its distance from the first. -/
def UniqueRatio (X : Type) [MetricSpace X] : Prop :=
  ∀ x y z w : X, dist x z + dist z y = dist x y → dist x w + dist w y = dist x y →
    dist x z = dist x w → z = w

/-- Simultaneous continuous interpolation by unique segments. -/
structure Interpolation {G X : Type} [Group G] [MetricSpace X] (ρ : G →* (X ≃ₜ X)) where
  c : unitInterval → X → X → X
  joint : Continuous (fun z : unitInterval × X × X => c z.1 z.2.1 z.2.2)
  start : ∀ x y, c 0 x y = x
  finish : ∀ x y, c 1 x y = y
  equiv : ∀ a t x y, c t (ρ a x) (ρ a y) = ρ a (c t x y)
  segment : ∀ s t x y, dist (c s x y) (c t x y) = dist x y * |(s:ℝ) - t|

def Pinched {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold JM ∞ M]
    (m : SmoothMetric M) : Prop := ∃ a b : ℝ, 0 < a ∧ a < b ∧
      SectionalTest m (fun k => -(b^2) ≤ k ∧ k ≤ -(a^2))

/-- E2. The clauses hold independently on every such Riemannian lift. -/
structure E2 : Prop where
  pinching : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [CompactSpace M] [ChartedSpace Euc4 M] [IsManifold JM ∞ M]
    (m : SmoothMetric M), NegativeSectional m → Pinched m
  metric : ∀ {G M X : Type} [Group G] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold JM ∞ M] [t : TopologicalSpace X]
    (m : SmoothMetric M), NegativeSectional m → ∀ d : Deck G M X,
    ∃ k : MetricSpace X, metricTopology k = t ∧ @LiftedMetric M X _ _ _ k m d.p
  ratio : OnLifted (fun {_ _ X} _ _ _ _ => UniqueRatio X)
  axes : OnLifted (fun d => ExistsAxes d.ρ)
  unique : OnLifted (fun d => UniqueAxes d.ρ)

/-- A normal parametrization in arclength multiples. The point of the
axis with the prescribed foot minimizes distance along every radial
geodesic. The local diffeomorphism at zero and the radial speed prescribe
a smooth orthonormal frame up to the one positive scale. -/
structure NormalMap {G M X : Type} [Group G] [TopologicalSpace M] [ChartedSpace Euc4 M]
    [MetricSpace X] (d : Deck G M X) (g : G) (c : ℝ → X) (N : Strip → X) : Prop where
  cont : Continuous N
  center : ∀ t, N (t,0) = c t
  periodic : ∀ (n : ℤ) (z : Strip), N (z.1+n,z.2) = d.ρ (g^n) (N z)
  rays : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (v : Euc3) (r s : ℝ),
    dist (N (t,r • v)) (N (t,s • v)) = ε * ‖v‖ * |r-s|
  normal : ∀ (z : Strip) (s : ℝ), dist (N z) (c z.1) ≤ dist (N z) (c s)
  local_frame : ∀ t : ℝ, IsLocalDiffeomorphAt JU JM ∞ (d.p ∘ N) (t,0)
  small : ∀ w w' : W, d.p (N (inc w)) = d.p (N (inc w')) → proj w = proj w'

/-- E3. Use the ordinary framed normal tube theorem on an embedded
geodesic, with the normal rays prolonged by completeness from E2. -/
def E3Tube : Prop :=
  ∀ {G M X : Type} [Group G] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold JM ∞ M] [MetricSpace X]
    (_o : Orientation M) (m : SmoothMetric M), NegativeSectional m →
    ∀ (d : Deck G M X), LiftedMetric m d.p → ∀ (g : G) (c : ℝ → X) (L : ℝ),
    Axis d.ρ g c L →
    (∃ e : Circle1 → M, IsEmbedding e ∧ ∀ t : ℝ, e (t : Circle1) = d.p (c t)) →
    ∃ N : Strip → X, NormalMap d g c N

/-- In radius s, the map s ↦ s · factor(s) is linear up to 1/2,
then s/(1-s). This is purely a radial choice for the compactification. -/
def factor (s : ℝ) : ℝ := if s ≤ 1/2 then 2 else 1/(1-s)

structure NormalBoundary {X Z : Type} [MetricSpace X] [MetricSpace Z] (v : Visual X Z)
    (c : ℝ → X) (N : Strip → X) where
  r : W → Z
  emb : IsEmbedding r
  neg : Z
  pos : Z
  neg_lim : Tendsto (v.ι ∘ c) atBot (𝓝 neg)
  pos_lim : Tendsto (v.ι ∘ c) atTop (𝓝 pos)
  neg_ideal : neg ∉ Set.range v.ι
  pos_ideal : pos ∉ Set.range v.ι
  distinct : neg ≠ pos
  range_eq : Set.range r = ({neg,pos} : Set Z)ᶜ
  formula : ∀ w : W, ‖w.2.val‖ < 1 →
    r w = v.ι (N (w.1, factor ‖w.2.val‖ • w.2.val))
  ideal : ∀ w : W, ‖w.2.val‖ = 1 → r w ∉ Set.range v.ι

def OnNormals (P : ∀ {M X : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [MetricSpace X],
    (X → M) → (ℝ → X) → (Strip → X) → Prop) : Prop :=
  ∀ {G M X : Type} [Group G] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold JM ∞ M] [MetricSpace X]
    (m : SmoothMetric M), NegativeSectional m → Pinched m →
    ∀ (d : Deck G M X), LiftedMetric m d.p → ProperSpace X → ∀ (g : G) (c : ℝ → X) (L : ℝ),
    Axis d.ρ g c L → ∀ N, NormalMap d g c N → P d.p c N

/-- E4. The normal exponential theorem and the partial visual model.
The smooth structure upstairs is pulled back by the covering map. -/
structure E4 : Prop where
  normal_exp : OnNormals (fun _ _ N => ∃ τ : Strip ≃ₜ _, ∀ z, τ z = N z)
  smooth : OnNormals (fun p _ N => IsLocalDiffeomorph JU JM ∞ (p ∘ N))
  visual : OnNormals (fun _ c N =>
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (v : Visual _ Z), Nonempty (NormalBoundary v c N))

end Niu
