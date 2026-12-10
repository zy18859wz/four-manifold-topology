import VIIISurfaceApplication

/-! Intersection-one paths may leave the generating set. A finite transverse
minimum for each pair is enough to prove that every nondisjoint curve has
infinite orbit under twisting. No resolution of an isolated tangency enters. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.PhaseIX.Surface
open Labels SurfaceIntersection SurfaceGenerators PhaseVIII Seed Seed.FillTransport

variable {S : ClosedOriented 2}

/-- Ordinary general position of two compact simple closed curves. -/
def GeneralPosition (S : ClosedOriented 2) : Prop :=
  ∀ a b : CurveClass S, ∃ k, TransverseIn S a b k

theorem minimum (position : GeneralPosition S) (a b : CurveClass S) :
    ∃ k, TransverseMin S a b k := by
  classical
  let existsN := position a b
  exact ⟨Nat.find existsN, Nat.find_spec existsN, fun _ => Nat.find_min' existsN⟩

theorem infinite_twist (position : GeneralPosition S) (D : DehnLaws S)
    {a b : CurveClass S} (meet : ¬ MeetIn S a b 0) :
    Injective (fun n : ℕ => D.twist a ^ n • b) := by
  obtain ⟨k,hk⟩ := minimum position a b
  have positive : 0 < k := Nat.pos_of_ne_zero (fun eqn => meet (eqn ▸ transverse_meet hk.1))
  intro m n same
  have hm := D.power hk m
  have hn := D.power hk n
  change D.twist a ^ m • b = D.twist a ^ n • b at same
  rw [same] at hm
  exact Nat.eq_of_mul_eq_mul_right (pow_pos positive 2) (le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1))

def twists (position : GeneralPosition S) (D : DehnLaws S) : TwistAction S where
  twist := D.twist
  fixes := D.fixes
  natural := D.natural
  dualOrbit h := infinite_twist position D h.2

/-- The modified nonseparating curve graph, with the classical transverse
geometric intersection number. -/
def IntersectionGraphConnected (S : ClosedOriented 2) : Prop :=
  ∀ a b : NonsepVertex S, Relation.ReflTransGen
    (fun u v : NonsepVertex S => TransverseMin S u.val v.val 1) a b

theorem connected (h : IntersectionGraphConnected S) : DualGraphConnected S := by
  intro a b
  have edge {u v : NonsepVertex S} (e : TransverseMin S u.val v.val 1) : MeetOnce S u.val v.val := by
    refine ⟨transverse_meet e.1, fun z => ?_⟩
    have bad := e.2 0 ((disjoint_iff _ _).mp z)
    omega
  exact (h a b).lift id (fun _ _ ht => edge ht)

/-- Existence of finitely many nonseparating twist generators. No
conditions relate intersections of the selected generators. -/
def FiniteGeneration (D : DehnLaws S) : Prop :=
  ∃ C : List (NonsepVertex S),
    Subgroup.closure (D.twist '' {c | ∃ v ∈ C, (v : CurveClass S) = c}) = ⊤

/-- Every positive surface mapping class has a positive smooth representative. -/
def SmoothClasses (S : ClosedOriented 2) : Prop :=
  (smoothPositive S).map (QuotientGroup.mk' (isotopicToOne (positive S))) = ⊤

open private class_transitive act from VIIISurfaceGenerators
theorem smooth_bands {g : ℕ} (o : Orientation 2 (surface g)) (hg : 0<g)
    (all : ImageTransitive (orientedSurface g o)) (smooth : SmoothClasses (orientedSurface g o)) :
    SmoothRepresentatives o := by
  let S := orientedSurface g o
  let k := FillTransport.first hg
  obtain ⟨B,full,_,_,im⟩ := FillChain.smooth_annulus k univ isOpen_univ (subset_univ _)
  let M : Band g := ⟨B,full⟩
  have ns : Nonseparating S (M.label o) := ⟨(M.param o).image,rfl,
    show IsConnected (range M.core)ᶜ by rw [show range M.core=range (FillChain.curve k) from im]; exact FillChain.nonseparating k⟩
  intro c hc
  obtain ⟨f,eqn⟩:=class_transitive all ⟨M.label o,ns⟩ ⟨c,hc⟩
  have mem : f ∈ (smoothPositive S).map (QuotientGroup.mk' (isotopicToOne (positive S))) :=
    smooth.symm ▸ Subgroup.mem_top f
  obtain ⟨h,hh,rfl⟩ := mem
  let e : Diff g := ⟨h.val.toEquiv,hh.1,hh.2⟩
  refine ⟨FillTransport.move e M,?_⟩
  have actEq : (QuotientGroup.mk h : MappingClass S) • M.label o=c := congrArg Subtype.val eqn
  rw [←actEq]
  change curveClass S _ = (QuotientGroup.mk h : MappingClass S) • curveClass S _
  rw [class_smul]
  exact congrArg (curveClass S) (Subtype.ext (FillTransport.move_image e M))

structure Laws (g : ℕ) (hg : 3≤g) where
  topological : ImageTransitive (parameter g hg)
  smooth : SmoothImages g hg
  generalPosition : GeneralPosition (parameter g hg)
  dehn : DehnLaws (parameter g hg)
  graph : IntersectionGraphConnected (parameter g hg)
  generate : FiniteGeneration dehn
  smoothing : SmoothClasses (parameter g hg)
  centerless : Subgroup.center (MappingClass (parameter g hg))=⊥
  baer : SurfaceHomotopy.Baer (parameter g hg)

def Laws.apply {g : ℕ} {hg : 3≤g} (h : Laws g hg) (orient : FundamentalClassTheorem) :
    ConditionalSphere.SurfaceLaws g hg where
  transitive a b ca cb := h.smooth a.core b.core a.smoothEmbedding b.smoothEmbedding ca.isConnected cb.isConnected
  representatives := smooth_bands _ (lt_of_lt_of_le (by decide : 0<3) hg) h.topological h.smoothing
  twists := twists h.generalPosition h.dehn
  connected := connected h.graph
  generators := h.generate.choose
  generate := h.generate.choose_spec
  centerless := h.centerless
  simpleIsotopy := SurfaceHomotopy.simple_isotopy h.baer
  simplex := LocalOrientation.chartBasis _ _
  localization := localization orient (parameter g hg)

end EmbeddedSurfaces.Geometry.PhaseIX.Surface
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.infinite_twist
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.connected
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.smooth_bands
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.Laws.apply
