import MarkedEvenState
import ActualEvenKernelMarking
import EvenReflectKnot
import EvenFullPower
import EvenRootLift
import EvenFirstSmooth
import EmbeddedSurfaces.Geometry.SeedFirstEvenCut

/-! The physical meridian generates the full pointwise stabilizer of the first smooth even axis. -/
noncomputable section
set_option maxRecDepth 6500
set_option quotPrecheck false
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace EmbeddedSurfaces.Geometry.Seed.MarkedEvenFirstRigidity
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

include hr in
theorem realized (d : ℝ) (hd : 0<d) (initial : ∀ i, orderOf (longitude (ts i))=0)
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
        SuccessorCharacter.Normalized (Boundary.meridian B.boundary q₀) (onLoops (B.unitSection (.const _ 1)) q₀) True ∧
        ((∀ i, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss i)) →
          IsMulTorsionFree (Loops _ (s.normalCircle 1)) → 
          IsMulTorsionFree (Loops _ ((B.unitSection (.const _ 1)) q₀))) ∧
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
              (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr) ∧
            EvenGeometricKernel.KernelAt r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu z ∧
            FreeBoundary.RootFree (onLoops (B.unitSection (.const _ 1)) q₀ z) ∧
            ((∀ n, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss n)) →
              IsMulTorsionFree (Loops _ (s.normalCircle 1)) →
              PowerTransport.Clean (Boundary.meridian B.boundary q₀) (onLoops (B.unitSection (.const _ 1)) q₀ z)) ∧
            (EvenReflectKnot.LocalFacts s → CurveRecovery.reflectsCyclicConjugates
              (onLoops (B.unitSection (.const _ 1)) q₀) z) := by
  obtain ⟨D,fwd,rev,M,a,hu,mark,edges,⟨roof⟩,initialMark,prior,inject,fwd₂,rev₂⟩ :=
    ActualEvenKernelMarking.realized r hr p A arcs ss ts k s T initial vertical
  obtain ⟨norm,tf⟩ := MarkedEvenState.status r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu hr mark
    initialMark edges (centerCharacter T) (center_positive T) ((centerEquiv T).isCyclic.mpr inferInstance) ss ts roof
  obtain ⟨C,emb,away,conn,w,signed⟩ := EvenFirstSmooth.first r hr d hd
  refine ⟨D,fwd,rev,M,a,hu,mark,edges,norm,tf,inject,fwd₂,rev₂,C,emb,away,conn,w,signed,?_⟩
  rw [signed,←show toLoop (.mk (EvenFirstCircuit.circuit (0:unitInterval) 1 (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr)))=
    EvenFirstWord.candidate r hr from EvenFirstCircuit.circuit_word ..]
  have order := ((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical
  let i := FirstEvenLines.i₀ r hr
  let j := FirstEvenLines.i₁ r hr
  have different : i≠j := fun eqn => Nat.zero_ne_one (congrArg Fin.val eqn)
  have ax := EvenGeometricAxis.axis r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu mark edges
    (centerCharacter T) (center_positive T) (longitude_null T) order (0:unitInterval) 1 i j
  have ker := EvenGeometricKernel.kernel r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu hr mark edges initialMark
    (centerCharacter T) (center_positive T) (longitude_null T) order (0:unitInterval) 1 i j
  have root := EvenRootLift.lift_root r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu mark
    (centerEquiv T) (center_positive T) (longitude_null T) (0:unitInterval) 1 i j (prior i j different)
  refine ⟨ax,ker,root,fun oldTF knotTF => ?_,fun facts => ?_⟩
  · exact EvenFullPower.physical r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu hr mark initialMark
      (centerCharacter T) (center_positive T) (0:unitInterval) 1 i j ss ts roof oldTF knotTF ax ker root
  · rw [EvenFirstCircuit.circuit_word]
    exact EvenReflectKnot.reflect r p A arcs o₀ fourSphereOrientation _ s D _ 1 a hu hr T mark edges initialMark
      ss ts roof vertical facts i j

end EmbeddedSurfaces.Geometry.Seed.MarkedEvenFirstRigidity
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedEvenFirstRigidity.realized
