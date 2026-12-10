import EvenGeometricAxis
import ActualEvenFirstMarking
import EvenFirstSmooth
import EmbeddedSurfaces.Geometry.SeedFirstEvenSurface

/-! The marked physical even circle and its translation interval under the actual first vertical push-off. -/
noncomputable section
set_option maxRecDepth 6500
set_option quotPrecheck false
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace EmbeddedSurfaces.Geometry.Seed.ActualEvenFirstAxis
open EvenVertical PageCover Rim.KnotAbelianization Rim.Cutoff Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base

variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (k : LongArc) (s : Cutoff k) (T : FramedTube s)
local notation "g₀" => 2*r
local notation "o₀" => integralOrientation g₀ (by omega)
local notation "pre" => EvenVertical.preliminarySurface r p A arcs o₀ fourSphereOrientation
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "x₀" => south g₀
local notation "q₀" => up x₀
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)
local notation "K₁" => preferred T

private theorem bclass {X : Type} [TopologicalSpace X] {z x y : X} (p : Path z x) (q : Path y y) (f : Path x x)
    (h : ∀ t,q t=f t) :
    ∃ b : Path z y, toLoop (.mk b ▷ .mk q ▷ (Path.Homotopic.Quotient.mk b).symm)=
      toLoop (.mk p ▷ .mk f ▷ (Path.Homotopic.Quotient.mk p).symm) := by
  have e := h 0
  rw [Path.source,Path.source] at e
  subst y
  have eqn : q=f := Path.ext (funext h)
  exact ⟨p,congrArg (fun l : Path x x => toLoop (.mk p ▷ .mk l ▷ (Path.Homotopic.Quotient.mk p).symm)) eqn⟩

include hr in
theorem realized (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 angleEquiv.symm) s.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B := nextTube c s D K₁ h
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s),
        EvenFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu ∧
        EvenAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D h 1 a ∧
        Injective (onLoops (B.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
        ∃ γ : C(Circle,surface g₀), Topology.IsEmbedding γ ∧ IsPathConnected (range γ)ᶜ ∧
          ∃ w : Path q₀ (γ 1),
            let z := toLoop (.mk w ▷ .mk (Rim.Cutoff.turn.map γ.continuous) ▷ (Path.Homotopic.Quotient.mk w).symm)
            z = EvenFirstWord.candidate r hr ∧
            EvenGeometricAxis.AxisAt r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu z
              (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr) := by
  obtain ⟨D,fwd,rev,M,a,hu,mark,edges,inject,fwd₂,rev₂⟩ :=
    ActualEvenFirstMarking.realized r hr p A arcs ss ts k s T initial vertical
  let u : unitInterval := ⟨1/4,by constructor <;> norm_num⟩
  let v : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  let i := FirstEvenLines.i₀ r hr
  let j := FirstEvenLines.i₁ r hr
  have hu₀ : 0<u := by change (0:ℝ)<1/4; norm_num
  have huv : u<v := by change (1/4:ℝ)<1/2; norm_num
  have hv₁ : v<1 := by change (1/2:ℝ)<1; norm_num
  let γ := EvenSimpleCircuit.curve u v i j
  let start := (EvenFirstCircuit.approach g₀ u).map (Horizontal.upper _).continuous
  obtain ⟨w,eqn⟩ := bclass start (Rim.Cutoff.turn.map γ.continuous)
    (EvenSimpleCircuit.freeLoop u v i j) (EvenSimpleCircuit.curve_parameter u v i j)
  have based := eqn.trans (congrArg toLoop (EvenSimpleCircuit.based_free u v i j).symm)
  refine ⟨D,fwd,rev,M,a,hu,mark,edges,inject,fwd₂,rev₂,γ,(EvenSimpleCircuit.simple huv i j).comp angleEquiv.symm.isEmbedding,
    FirstEvenSurface.nonseparating r hr hu₀ huv hv₁,w,based.trans (EvenFirstCircuit.circuit_word u v i j),?_⟩
  rw [based]
  exact EvenGeometricAxis.axis r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu mark edges
    (centerCharacter T) (center_positive T) (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical)
    u v i j

include hr in
theorem smooth (d : ℝ) (hd : 0<d) (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 angleEquiv.symm) s.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B := nextTube c s D K₁ h
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s),
        EvenFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu ∧
        EvenAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D h 1 a ∧
        Injective (onLoops (B.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
        ∃ C : Realization (EvenFirstSmooth.strip r hr) d,
          IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (CollaredCircle.smoothCore C) ∧
          q₀ ∉ C.chart.source ∧ IsPathConnected (range (CollaredCircle.smoothCore C))ᶜ ∧
          ∃ w : Path q₀ (CollaredCircle.smoothCore C 1),
            let z := toLoop (.mk w ▷ .mk (Rim.Cutoff.turn.map (CollaredCircle.smoothCore C).continuous)
              ▷ (Path.Homotopic.Quotient.mk w).symm)
            z = EvenFirstWord.candidate r hr ∧
            EvenGeometricAxis.AxisAt r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu z
              (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr) := by
  obtain ⟨D,fwd,rev,M,a,hu,mark,edges,inject,fwd₂,rev₂,γ,_,_,q,qw,ax⟩ :=
    realized r hr p A arcs ss ts k s T initial vertical
  obtain ⟨C,emb,away,conn,w,word⟩ := EvenFirstSmooth.first r hr d hd
  refine ⟨D,fwd,rev,M,a,hu,mark,edges,inject,fwd₂,rev₂,C,emb,away,conn,w,word,?_⟩
  rw [word,←qw]
  exact ax

end EmbeddedSurfaces.Geometry.Seed.ActualEvenFirstAxis
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualEvenFirstAxis.realized
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualEvenFirstAxis.smooth
