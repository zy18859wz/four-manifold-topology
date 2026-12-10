import EmbeddedSurfaces.Surface.FillAnnularChain
import EmbeddedSurfaces.Geometry.AnnularCutCover

/-! The two intrinsic HNN hypotheses at any chart with the indicated chain
curve as its actual core. The computation allows either angular orientation. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open RimIncidence
variable {g : ℕ}

private theorem detected (k : Fin (2*g)) :
    ∃ d : C(surface g,Circle), Nonempty ((d.comp (curve k)).Homotopy (ContinuousMap.id Circle)) := by
  let i : Fin g:=⟨k.val/2,by have:=k.isLt; omega⟩
  by_cases even : k.val%2=0
  · refine ⟨Cycles.horizontal i,?_⟩
    have h : (Cycles.horizontal i).comp (curve k)=.id Circle := by
      apply ContinuousMap.ext; intro z; simpa [curve,even,i] using Cycles.horizontal_hole_self i z
    rw [h]; exact ⟨.refl _⟩
  · exact ⟨SeamTest.phase i,by simpa only [curve,even,ite_false] using Nonempty.intro (SeamTest.gap_homotopy i)⟩

theorem curve_injective_on_loops (k : Fin (2*g)) (x : Circle) :
    Injective (onLoops (curve k) x) := by
  obtain ⟨d,⟨H⟩⟩:=detected k
  let E : HomotopyEquiv Circle Circle := ⟨d.comp (curve k),.id _,⟨H⟩,⟨H⟩⟩
  have inj : Injective (onLoops (d.comp (curve k)) x) := (loopEquiv E x).injective
  intro a b eqn; apply inj
  rw [onLoops_comp,onLoops_comp,eqn]

theorem core_eligible (k : Fin (2*g)) (j : C(Rim.Annulus,surface g)) (emb : IsOpenEmbedding j)
    (trace : range (AnnularCut.core j)=range (curve k)) :
    IsPathConnected (range (AnnularCut.core j))ᶜ ∧ Injective (onLoops (AnnularCut.core j) 1) := by
  constructor
  · rw [trace]
    letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) (surface g)
    exact (embedded k).isClosed_range.isOpen_compl.isConnected_iff_isPathConnected.mp (nonseparating k)
  · have ec : IsEmbedding (AnnularCut.core j) := emb.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))
    let E:=(ec.toHomeomorph.trans (Homeomorph.setCongr trace)).trans (embedded k).isEmbedding.toHomeomorph.symm
    have repr : (curve k).comp (E:C(Circle,Circle))=AnnularCut.core j := by
      apply ContinuousMap.ext; intro z
      let p : range (curve k) := ⟨AnnularCut.core j z,trace ▸ mem_range_self z⟩
      exact congrArg Subtype.val ((embedded k).isEmbedding.toHomeomorph.apply_symm_apply p)
    rw [←repr]
    intro a b eqn
    apply (loopEquiv E.toHomotopyEquiv 1).injective
    apply curve_injective_on_loops k (E 1)
    exact (onLoops_comp _ _ _ _).symm.trans (eqn.trans (onLoops_comp _ _ _ _))

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.curve_injective_on_loops
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.core_eligible
