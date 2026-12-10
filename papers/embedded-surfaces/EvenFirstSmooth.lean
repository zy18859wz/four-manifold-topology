import SmoothStripRealization
import EmbeddedSurfaces.Geometry.SeedAnnulusCoreImmersion
import EmbeddedSurfaces.Geometry.SeedStripRetraction
import EmbeddedSurfaces.Geometry.SeedEvenRibbonOpen

/-! The marked smooth first even curve. Its upper and lower arms have the
exact signed word at the southern basepoint and its complement remains
path connected after smoothing inside their common ribbon. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.Seed.EvenFirstSmooth
open RimIncidence PageBoundary ProductMarking FirstChords FirstEvenLines EvenFirstCircuit EvenSimpleCircuit
open CollaredCircle MarkedAnnulusPaths
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable (r : ℕ) (hr : 0<r)
local notation "g" => 2*r
local notation "i" => i₀ r hr
local notation "j" => i₁ r hr
local notation "a" => EvenRibbon.center false
local notation "b" => EvenRibbon.center true
def strip := EvenRibbon.annulus i j
variable {d : ℝ} (M : Realization (strip r hr) d)

def marking : (curve a b i j).Homotopy (smoothCore M) :=
  (core_homotopy M half).cast (ContinuousMap.ext (EvenRibbon.center_at i j)) rfl

private theorem carry {X : Type} [TopologicalSpace X] {c k : C(Circle,X)} (h : c.Homotopy k)
    {x y : X} (α : Path x y) (f : Path y y) (he : ∀ t, c (Rim.Cutoff.turn t)=f t) :
    ∃ p : Path x (k 1),toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map k.continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
      toLoop (.mk α ▷ .mk f ▷ (Path.Homotopic.Quotient.mk α).symm) := by
  have y' := he 0
  rw [Path.source,Path.source] at y'
  subst y
  have eqn : Rim.Cutoff.turn.map c.continuous=f := Path.ext (funext he)
  have e := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt h Rim.Cutoff.turn)
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  rw [eqn] at e
  refine ⟨α.trans (h.evalAt 1),congrArg toLoop ?_⟩
  simp only [Path.Homotopic.Quotient.mk_trans,rev_trans,Path.Homotopic.Quotient.trans_assoc]
  rw [←Path.Homotopic.Quotient.trans_assoc (.mk (h.evalAt 1)) (.mk (Rim.Cutoff.turn.map k.continuous)),←e]
  simp

theorem signed : ∃ p : Path (Horizontal.upper g (south g)) (smoothCore M 1),
    toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map (smoothCore M).continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
      EvenFirstWord.candidate r hr := by
  let α:=(approach g a).map (Horizontal.upper g).continuous
  obtain ⟨w,e⟩:=carry (marking r hr M) α (freeLoop a b i j) (curve_parameter a b i j)
  exact ⟨w,e.trans ((congrArg toLoop (based_free a b i j).symm).trans (circuit_word a b i j))⟩

private theorem outside : JoinedIn (strip r hr '' HalfStrip.inner)ᶜ (strip r hr MarkedAnnulusPaths.upper) (strip r hr MarkedAnnulusPaths.lower) := by
  apply HalfStrip.outside_of_connected _ (EvenRibbon.embedding i j) (EvenRibbon.open_middle i j)
  have eqn : (strip r hr).comp (edgeAt half)=curve a b i j := ContinuousMap.ext (EvenRibbon.center_at i j)
  change IsPathConnected (range ((strip r hr).comp (edgeAt half)))ᶜ
  rw [eqn]
  exact FirstEvenSurface.nonseparating r hr (show (0:ℝ)<1/4 by norm_num) (show (1/4:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)

theorem nonseparating (hd : 0<d) : IsPathConnected (range (smoothCore M))ᶜ :=
  CollaredCircle.connected M (EvenRibbon.embedding i j) hd (outside r hr)

theorem away : Horizontal.upper g (south g)∉M.chart.source := by
  intro hx
  let x:=Horizontal.upper g (south g)
  let q:=M.chart x
  have eqn : strip r hr (M.coord q)=x := (M.trace q).symm.trans (M.chart.left_inv hx)
  have hmid:=M.thin q
  have plotted : x∈EvenRibbon.annulus i j '' HalfStrip.inner :=
    ⟨M.coord q,⟨show 0<(M.coord q).2.val by linarith [hmid.1],show (M.coord q).2.val<1 by linarith [hmid.2]⟩,eqn⟩
  rw [EvenRibbon.image_inner] at plotted
  have coord : EvenRibbon.pc x=(south g,1) := (actual g).apply_symm_apply _
  change (_ ∧ (EvenRibbon.pc x).1∈_) ∨ (_ ∧ (EvenRibbon.pc x).1∈_) at plotted
  rw [coord] at plotted
  have no := (lt_irrefl (1:unitInterval))
  have p := plotted.elim (fun h => h.2) (fun h => (no h.1).elim)
  have per : south g∈perimeter g := by
    have k:=(wall_iff (south g,half)).mpr (south_mem _ half)
    exact k.resolve_left (by rintro (e|e) <;> norm_num [half,Subtype.ext_iff] at e)
  obtain ⟨v,s,_,he⟩:=(EvenRibbon.perimeter_iff i per).mp p
  have pos : 0<(EvenRibbon.endpoint g v s).val := by
    have ke:=abs_le.mp (@EvenRibbon.bound (2*r) s)
    have sm:=@EvenRibbon.w_small (2*r)
    cases v <;> simp only [EvenRibbon.endpoint,Bool.false_eq_true,ite_false,ite_true] <;> linarith [ke.1,ke.2]
  change PolygonTransport.quotient g (southAt (EvenRibbon.endpoint g v s))=PolygonTransport.quotient g (southAt 0) at he
  rcases Quotient.exact he with same|⟨k,v,u,e,_⟩
  · exact pos.ne' (congrArg (fun t : HeightBall.Square => t.val.1) same)
  · exact (by norm_num : (-1:ℝ)≠1) (congrArg (fun t : HeightBall.Square => t.val.2) e)

/-- One smoothly embedded, signed, nonseparating first circle, disjoint
from the basepoint, simultaneously realizes the mixed page word. -/
theorem first (d : ℝ) (hd : 0<d) : ∃ M : Realization (strip r hr) d,
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (smoothCore M) ∧ Horizontal.upper g (south g)∉M.chart.source ∧
    IsPathConnected (range (smoothCore M))ᶜ ∧
    ∃ p : Path (Horizontal.upper g (south g)) (smoothCore M 1),
      toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map (smoothCore M).continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
      EvenFirstWord.candidate r hr := by
  obtain ⟨M⟩:=SmoothStrip.realization (strip r hr) (EvenRibbon.embedding i j) (EvenRibbon.open_middle i j) d hd
  exact ⟨M,smoothEmbedding M,away r hr M,nonseparating r hr M hd,signed r hr M⟩
end EmbeddedSurfaces.Geometry.Seed.EvenFirstSmooth
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstSmooth.signed
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstSmooth.nonseparating
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstSmooth.first
