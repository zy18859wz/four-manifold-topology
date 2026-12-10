import EmbeddedSurfaces.Geometry.MarkedVerticalBlock
import EmbeddedSurfaces.Geometry.SeedOddMarkedRoute

/-! Based top-edge words and page avoidance for the three signed strips.
These comparisons use the actual marked product and its existing basings. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.Seed.PhysicalVerticalMarks
open MarkedAnnulusPaths VerticalSourceCore PageBoundary PageCover ProductMarking HorizontalBank
open Rim Rim.Cutoff RimIncidence Rim.RoofStep Rim.NormalUpdate
attribute [local irreducible] ProductMarking.actual
variable {g : ℕ} (hg : 0<g) (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock)
local notation "S" => strip hg i θ

theorem strip_embedding : IsEmbedding S := by
  apply ((strip hg i θ).continuous.isClosedEmbedding ?_).isEmbedding
  intro a b eqn
  have h := (VerticalAnnuli.embedded g hg).injective eqn
  change ((i,θ a.1),a.2)=((i,θ b.1),b.2) at h
  exact Prod.ext (θ.injective (congrArg (fun v => v.1.2) h))
    (congrArg (fun v : (CircuitIndex.Color g × BoundaryCircles.Clock) × unitInterval => v.2) h)

theorem strip_pages (z : Cylinder) (hz : (z.2:ℝ)∈Ioo (1/3:ℝ) (2/3)) (x : Page g) :
    S z ≠ Horizontal.upper g x ∧ S z ≠ Horizontal.lower g x := by
  let h := fun x : surface g => ((surfaceEquiv g x).val.2:ℝ)
  have k : h (S z)=z.2.val := congrArg (fun q : Page g × unitInterval => q.2.val)
    ((actual g).apply_symm_apply ((VerticalAnnuli.boundary g hg (i,θ z.1)).val,z.2))
  have u : h (Horizontal.upper g x)=1 := congrArg (fun q : Page g × unitInterval => q.2.val) ((actual g).apply_symm_apply (x,1))
  have l : h (Horizontal.lower g x)=0 := congrArg (fun q : Page g × unitInterval => q.2.val) ((actual g).apply_symm_apply (x,0))
  constructor
  · intro e; have hu := k.symm.trans ((congrArg h e).trans u); linarith [hz.2]
  · intro e; have hl := k.symm.trans ((congrArg h e).trans l); linarith [hz.1]

theorem different (j : CircuitIndex.Color g) (φ : Circle ≃ₜ BoundaryCircles.Clock) (ne : i≠j) :
    Disjoint (range S) (range (strip hg j φ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨v,eqn⟩
  exact ne ((congrArg (fun w : (CircuitIndex.Color g × BoundaryCircles.Clock) × unitInterval => w.1.1)
    ((VerticalAnnuli.embedded g hg).injective eqn)).symm)

private theorem first_at (θ : Circle ≃ₜ BoundaryCircles.Clock)
    (start : strip hg 0 θ MarkedAnnulusPaths.upper=Horizontal.upper g (south g)) :
    (VerticalAnnuli.boundary g hg (0,θ 1)).val=south g := by
  have h := congrArg (fun x : surface g => (surfaceEquiv g x).val.1) start
  have a := congrArg Prod.fst ((actual g).apply_symm_apply ((VerticalAnnuli.boundary g hg (0,θ 1)).val,(1:unitInterval)))
  have b := congrArg Prod.fst ((actual g).apply_symm_apply (south g,(1:unitInterval)))
  exact a.symm.trans (h.trans b)

theorem southern (θ : Circle ≃ₜ BoundaryCircles.Clock)
    (start : strip hg 0 θ MarkedAnnulusPaths.upper=Horizontal.upper g (south g)) :
    strip hg 0 θ MarkedAnnulusPaths.lower=Horizontal.lower g (south g) ∧ ∀ t,Horizontal.lambda g t∈range (strip hg 0 θ) := by
  have eqn := first_at hg θ start
  constructor
  · apply Subtype.ext
    change ((actual g).symm ((VerticalAnnuli.boundary g hg (0,θ 1)).val,0)).val=_
    rw [eqn]; rfl
  · intro t; refine ⟨(1,unitInterval.symm t),Subtype.ext ?_⟩
    change ((actual g).symm ((VerticalAnnuli.boundary g hg (0,θ 1)).val,_)).val=_
    rw [eqn]; rfl

def topWord (β : C(Cylinder,surface g)) := onLoops (β.comp (edgeAt 1)) 1 (toLoop (.mk turn))

theorem main_word : castGroup (starting_point hg) (topWord (strip hg 0 angleEquiv.symm)) =
    onLoops (Horizontal.upper g) (south g) (SeamLongitudes.main g hg) := by
  exact (congrArg (castGroup (starting_point hg))
    (slide hg 0 angleEquiv.symm (reference 0) (toLoop (.mk turn))).symm).trans (main_reference hg 0)

theorem reverse_word : castGroup (reverse_start hg) (topWord (strip hg 0 reverseAngle)) =
    onLoops (Horizontal.upper g) (south g) (SeamLongitudes.main g hg)⁻¹ := by
  exact (congrArg (castGroup (reverse_start hg))
    (slide hg 0 reverseAngle (reference 0) (toLoop (.mk turn))).symm).trans (reverse_reference hg 0)

theorem exceptional_word (r : ℕ) :
    rebase ((OddPeripheralMarks.exceptionalAccess r).map (Horizontal.upper _).continuous)
      (castGroup (odd_start r) (topWord (strip (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle))) =
      onLoops (Horizontal.upper _) (south _) (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r)) := by
  have z := slide (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle (reference 0) (toLoop (.mk turn))
  have h := OddPeripheralMarks.other_reference r 0
  exact (congrArg (rebase ((OddPeripheralMarks.exceptionalAccess r).map (Horizontal.upper _).continuous))
    (congrArg (castGroup (odd_start r)) z.symm)).trans (h.trans (congrArg _ (OddPeripheralMarks.other_generator r)))
end EmbeddedSurfaces.Geometry.Seed.PhysicalVerticalMarks
#print axioms EmbeddedSurfaces.Geometry.Seed.PhysicalVerticalMarks.exceptional_word
