import ActualPolynomialSeeds
import ParityFillingSites
import EmbeddedSurfaces.Surface.LabelRigidBands

/-! Full smooth histories on an ordered system with trivial labelled
stabilizer. The basepoint and widths are chosen before the first surgery.
The conclusions about the stabilizer here concern the parameter surface. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Rim.KnotAbelianization RimIncidence Labels RoofStep
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

/-- Each indexed knot is inserted on its specified smooth band after
narrowing. Exactly the same based coordinate along the core is retained. -/
theorem band_sites (D : List (Band g))
    (k : ℕ → LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)) :
    ∃ (q : surface g) (A : Fin D.length → Site Σ₀), ∀ i,
      (A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (preferred (T i)) ∧ AnnularCut.core (A i).cylinder=(D.get i).core ∧
      q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d := by
  let raw (i : Fin D.length) := (show FramedSite Σ₀ from
    ⟨(D.get i).chart,(D.get i).onto,k i,s i,T i⟩).site
  obtain ⟨q,off⟩:=Site.common_outside (List.ofFn raw)
  choose r hr small eqn using fun i => off (raw i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact ⟨q,fun i=>(raw i).scale (r i) (hr i),fun i=>⟨rfl,HEq.rfl,HEq.rfl,eqn i,small i⟩⟩

variable {X : ClosedOriented 4}
private theorem faithful_at (B : Embedded Σ₀ X) {u v : surface g} (p : Path u v) (faith : Injective (B.push u)) :
    Injective (B.push v) := by
  intro x y h
  apply (rebase p).injective
  apply faith
  exact (rebase_naturality B.section p x).trans ((congrArg (rebase (p.map B.section.continuous)) h).trans
    (rebase_naturality B.section p y).symm)

/-- For any actual normalized faithful seed on this parameter, choose the
entire labelled smooth history on a prescribed first band. Every prefix
remains faithful and induces the zero map on integral first homology. -/
theorem rigid_history (hg : 2≤g) (head : Band g) (conn : IsPathConnected (range head.core)ᶜ)
    (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : tw.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (B : Embedded Σ₀ X) (u : surface g) (faith : Injective (B.push u)) (norm : B.NormalizedAt u) :
    ∃ (F : Family (show 0<g by omega) head) (tail : List (Band g)),
      let D:=List.ofFn F.band ++ tail
      let classes:=D.map (Band.label o)
      classes.Nodup ∧ classes.IsChain (MeetOnce Σ₀) ∧
      (∀ c∈classes,Nonseparating Σ₀ c) ∧ stabilizer Σ₀ classes=⊥ ∧
      ∀ (k : ℕ→LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)),
        ∃ (q : surface g) (A : Fin D.length → Site Σ₀),
          (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (preferred (T i)) ∧ AnnularCut.core (A i).cylinder=(D.get i).core ∧
            q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d) ∧
          ∀ n : ℕ,let Y:=B.perform ((List.ofFn A).take n)
            Injective (Y.push q) ∧ Y.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom Y.section)=0 := by
  obtain ⟨F,tail,nd,ch,ns,rig⟩:=anchored o hg head conn trans smooth tw connected C gen centerless
  refine ⟨F,tail,nd,ch,ns,rig,?_⟩
  intro k s T
  obtain ⟨q,A,sites⟩:=band_sites o (List.ofFn F.band++tail) k s T
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let p : Path u q:=PathConnectedSpace.somePath u q
  refine ⟨q,A,sites,?_⟩
  intro n
  let l : List (Site Σ₀):=(List.ofFn (n:=(List.ofFn (n:=2*g) F.band++tail).length) A).take n
  let Y:=B.perform l
  have base:=B.normalized_history q l (B.normalized_rebase p norm)
  exact ⟨B.faithful_history q l (faithful_at o B p faith),base,
    section_first_homology_zero Y.surfaceIn Y.tube q base.choose_spec.2⟩
end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.band_sites
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.rigid_history
