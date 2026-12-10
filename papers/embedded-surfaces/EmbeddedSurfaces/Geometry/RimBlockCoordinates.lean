import EmbeddedSurfaces.Geometry.RimReplacement

/-! The annular chart of an embedded surface is determined by an ambient
product block whose intersection with it is precisely the zero cylinder. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Rim

private def cylinderProjection (b : Block) : Annulus := (b.1,b.2.1)
private theorem cylinderProjection_smooth : ContMDiff blockModel annulusModel ∞ cylinderProjection :=
  contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)
private theorem cylinder_smooth : ContMDiff annulusModel blockModel ∞ (annulusMap straight) := by
  apply contMDiff_fst.prodMk
  exact ((contDiff_id.prodMk (contDiff_const (c := (0:ℂ)))).contMDiff).comp contMDiff_snd

section Chart
variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (Euclid 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace X] [ChartedSpace (Euclid 4) X] [IsManifold (𝓡 4) ∞ X]
  (f : S → X) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  (B : PartialDiffeomorph blockModel (𝓡 4) Block X ∞) (full : B.source = univ)
  (meet : ∀ b, B b ∈ range f ↔ b.2.2=0)

private def liftCylinder (p : Annulus) : S := ((meet (annulusMap straight p)).2 rfl).choose
private theorem liftCylinder_eq (p : Annulus) : f (liftCylinder f B meet p) = B (annulusMap straight p) :=
  ((meet (annulusMap straight p)).2 rfl).choose_spec

include hf full in
private theorem liftCylinder_smooth : ContMDiff annulusModel (𝓡 2) ∞ (liftCylinder f B meet) := by
  have hB : ContMDiff blockModel (𝓡 4) ∞ B := contMDiffOn_univ.mp (full ▸ B.contMDiffOn_toFun)
  have eq : f ∘ liftCylinder f B meet = B ∘ annulusMap straight := funext (liftCylinder_eq f B meet)
  have hcomp : ContMDiff annulusModel (𝓡 4) ∞ (f ∘ liftCylinder f B meet) := eq ▸ hB.comp cylinder_smooth
  exact (ContMDiff.iff_comp_isImmersion hf.isImmersion).mpr
    ⟨hf.isEmbedding.isInducing.continuous_iff.mpr hcomp.continuous,hcomp⟩

include meet in
private theorem cylinder_of_point {s : S} (h : f s ∈ B.target) :
    annulusMap straight (cylinderProjection (B.symm (f s))) = B.symm (f s) := by
  have hb : B (B.symm (f s)) = f s := B.right_inv h
  have hz := (meet (B.symm (f s))).1 (hb.symm ▸ mem_range_self s)
  exact Prod.ext rfl (Prod.ext rfl hz.symm)

include hf full meet in
/-- Restriction of a smooth ambient block to the intrinsic smooth source.
Only smooth embeddedness and the exact cylinder membership are required. -/
def annulusOfBlock : PartialDiffeomorph (𝓡 2) annulusModel S Annulus ∞ where
  toFun s := cylinderProjection (B.symm (f s))
  invFun := liftCylinder f B meet
  source := f ⁻¹' B.target
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := by
    change f (liftCylinder f B meet p) ∈ B.target
    rw [liftCylinder_eq f B meet p]
    exact B.map_source (full ▸ mem_univ _)
  left_inv' s hs := by
    apply hf.isEmbedding.injective
    exact (liftCylinder_eq f B meet _).trans ((congrArg B (cylinder_of_point f B meet hs)).trans (B.right_inv hs))
  right_inv' p _ := by
    exact (congrArg (fun x => cylinderProjection (B.symm x)) (liftCylinder_eq f B meet p)).trans
      (congrArg cylinderProjection (B.left_inv (full ▸ mem_univ (annulusMap straight p))))
  open_source := B.open_target.preimage hf.contMDiff.continuous
  open_target := isOpen_univ
  contMDiffOn_toFun := cylinderProjection_smooth.comp_contMDiffOn
    (B.contMDiffOn_invFun.comp hf.contMDiff.contMDiffOn (mapsTo_preimage _ _))
  contMDiffOn_invFun := (liftCylinder_smooth f hf B full meet).contMDiffOn

theorem annulusOfBlock_source : (annulusOfBlock f hf B full meet).source = f ⁻¹' B.target := rfl
theorem annulusOfBlock_target : (annulusOfBlock f hf B full meet).target = univ := rfl

theorem annulusOfBlock_forward (s : S) : annulusOfBlock f hf B full meet s =
    ((B.symm (f s)).1,(B.symm (f s)).2.1) := rfl

theorem annulusOfBlock_inverse (p : Annulus) :
    f ((annulusOfBlock f hf B full meet).symm p) = B (annulusMap straight p) :=
  liftCylinder_eq f B meet p

theorem annulusOfBlock_compatible {s : S} (hs : s ∈ (annulusOfBlock f hf B full meet).source) :
    f s = B (annulusMap straight ((annulusOfBlock f hf B full meet) s)) := by
  change f s = B (annulusMap straight (cylinderProjection (B.symm (f s))))
  exact ((congrArg B (cylinder_of_point f B meet hs)).trans (B.right_inv hs)).symm
end Chart

namespace Coordinates
variable {X : ClosedOriented 4} (F : SurfaceIn X)
  (B : PartialDiffeomorph blockModel (𝓡 4) Block X.carrier ∞)
  (full : B.source = univ) (meet : ∀ b, B b ∈ range F.parametrization ↔ b.2.2=0)

def ofBlock : Coordinates F where
  annulus := annulusOfBlock F.parametrization F.embedded B full meet
  annulus_onto := rfl
  block := B
  block_full := full
  preimage_block := rfl
  on_annulus _ hs := annulusOfBlock_compatible F.parametrization F.embedded B full meet hs

@[simp] theorem ofBlock_block : (ofBlock F B full meet).block = B := rfl

theorem ofBlock_core (a : Annulus) :
    F.parametrization ((ofBlock F B full meet).annulus.symm a) = B (annulusMap straight a) :=
  annulusOfBlock_inverse F.parametrization F.embedded B full meet a

end Coordinates
end EmbeddedSurfaces.Geometry.Rim
