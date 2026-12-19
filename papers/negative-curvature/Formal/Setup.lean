module

public import Formal.Universal
public import Formal.Mounted
public import Formal.Shortest
public import Formal.Sign

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff
local notation "JM" => 𝓘(ℝ, Euc4)
local notation "JU" => 𝓘(ℝ, Strip)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Euc4 M]

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace Euc4 M] in
theorem path_connected_of_deck {X G : Type} [Group G] [TopologicalSpace X]
    (d : Deck G M X) : PathConnectedSpace M := by
  let := d.universal
  exact Function.Surjective.pathConnectedSpace d.onto d.continuous_p

variable [IsManifold JM ∞ M]

/-- Concrete choices made once per basepoint. There is no map of mapping
class groups in the data. Construction is proved in exists_setup. -/
structure Setup (q : M) where
  X : Type
  [metricX : MetricSpace X]
  [properX : ProperSpace X]
  d : Deck (FundamentalGroup M q) M X
  mark : Marked q d
  metric : SmoothMetric M
  neg : NegativeSectional metric
  lifted : LiftedMetric metric d.p
  pinched : Pinched metric
  iso : ∀ h, Isometry (d.ρ h)
  cocpt : CocompactDeck d.ρ
  I : Interpolation d.ρ
  uniq : UniqueAxes d.ρ
  g : FundamentalGroup M q
  c : ℝ → X
  len : ℝ
  shortest : ShortestAxis d.ρ g c len
  a : Frame d g
  normal : NormalMap d g c a.τ
  loc : IsLocalDiffeomorph JU JM ∞ (d.p ∘ a.τ)
  Z : Type
  [metricZ : MetricSpace Z]
  [compactZ : CompactSpace Z]
  v : Visual X Z
  b : NormalBoundary v c a.τ

attribute [instance] Setup.metricX Setup.properX Setup.metricZ Setup.compactZ

namespace Setup
variable {q : M} (w : Setup q)

omit [SecondCountableTopology M] in
theorem action_eq : w.d.act = based q := by
  let := path_connected_of_deck w.d
  exact base_unique q w.mark.compare (based_formula q)

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

theorem mal : Malnormal (Subgroup.zpowers w.g) :=
  w.shortest.malnormal w.uniq w.iso

include w in
theorem center : Subgroup.center (FundamentalGroup M q) = ⊥ :=
  w.a.center w.cocpt w.uniq w.iso w.shortest

def s : Charts w.g := ChartChoice.fixed _ w.mal

end Setup

variable [CompactSpace M]

/-- A tangent coordinate frame at each possible origin. Only its value
at the initial point of the selected geodesic is used. -/
abbrev Reference (M : Type) [TopologicalSpace M] [ChartedSpace Euc4 M] :=
  ∀ x : M, TangentSpace JM x ≃ₗ[ℝ] Strip

/-- Construct all geometric choices. The metric induces the given covering
topology. A proof that the projected axis is embedded precedes the use of E3. -/
theorem exists_setup_signed (two : E2) (three : E3Tube) (four : E4)
    (o : Orientation M) (q : M) (hn : HasNegativeCurvature M) (r : Reference M) :
    ∃ w : Setup q, 0 < jac (r (w.d.p (w.c 0))) (w.d.p ∘ w.a.τ) := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨X,t,d,hmark⟩ := coveringInput.cover M q
  obtain ⟨k,hk,hl⟩ := two.metric m hm d
  subst t
  let : ProperSpace X := lifted_proper m hm d hl
  have hi := lifted_isometric m hm d hl
  have hc := lifted_cocompact m hm d hl
  have hu := two.unique m hm d hl
  have pin := two.pinching m hm
  obtain ⟨I⟩ := interpolation_of_ratio d.ρ hl.segments (two.ratio m hm d hl) hi
  obtain ⟨g,c,L,h⟩ := d.shortest (d.moving_of_orientation o I) hi hc (two.axes m hm d hl)
  have embed := h.embedded d.p d.continuous_p d.fiber
  obtain ⟨N₀,h₀⟩ := three o m hm d hl g c L h.toAxis embed
  obtain ⟨N,hN,hj,_⟩ := h₀.with_sign (r (d.p (c 0)))
  obtain ⟨τ,hτ⟩ := four.normal_exp m hm pin d hl ‹ProperSpace X› g c L h.toAxis N hN
  have e : N = ⇑τ := (funext hτ).symm
  subst N
  let a : Frame d g := ⟨τ,hN.periodic,hN.small⟩
  have hs := four.smooth m hm pin d hl ‹ProperSpace X› g c L h.toAxis τ hN
  obtain ⟨Z,kz,cz,v,⟨b⟩⟩ := four.visual m hm pin d hl ‹ProperSpace X› g c L h.toAxis τ hN
  exact ⟨{
    X := X, d := d, mark := hmark, metric := m, neg := hm, lifted := hl,
    pinched := pin, iso := hi, cocpt := hc, I := I, uniq := hu, g := g, c := c, len := L,
    shortest := h, a := a, normal := hN, loc := hs, Z := Z, v := v, b := b },hj⟩

def setupFramed (two : E2) (three : E3Tube) (four : E4)
    (o : Orientation M) (q : M) (hn : HasNegativeCurvature M) (r : Reference M) : Setup q :=
  (exists_setup_signed two three four o q hn r).choose

def setup (two : E2) (three : E3Tube) (four : E4)
    (o : Orientation M) (q : M) (hn : HasNegativeCurvature M) : Setup q :=
  setupFramed two three four o q hn (fun _ => Classical.choice ref_exists)

end Niu
