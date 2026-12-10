import EmbeddedSurfaces.Geometry.RimLocal
import EmbeddedSurfaces.Geometry.RimImmersion

/-! Surgery on an actual parametrized embedded surface. A product chart
describes the intersection of the old surface with an open block in the ambient
four-manifold. The replacement parametrization has the original closed oriented
surface as its domain. -/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

variable {X : ClosedOriented 4} {F : SurfaceIn X}

/-- Product coordinates for the old embedded pair. The inverse image condition
excludes other sheets of the surface from the entire block. -/
structure Coordinates (F : SurfaceIn X) where
  annulus : PartialDiffeomorph (𝓡 2) annulusModel F.surface.carrier Annulus ∞
  annulus_onto : annulus.target = univ
  block : PartialDiffeomorph blockModel (𝓡 4) Block X.carrier ∞
  block_full : block.source = univ
  preimage_block : F.parametrization ⁻¹' block.target = annulus.source
  on_annulus : ∀ x ∈ annulus.source, F.parametrization x = block (annulusMap straight (annulus x))

namespace Coordinates

variable (c : Coordinates F) (k : LongArc)

def replaceMap (x : F.surface.carrier) : X.carrier := by
  classical
  exact if x ∈ c.annulus.source then c.block (annulusMap k.arc (c.annulus x))
    else F.parametrization x

theorem replace_on {x} (hx : x ∈ c.annulus.source) :
    c.replaceMap k x = c.block (annulusMap k.arc (c.annulus x)) := by
  simp [replaceMap, hx]

theorem replace_off {x} (hx : x ∉ c.annulus.source) :
    c.replaceMap k x = F.parametrization x := by
  simp [replaceMap, hx]

theorem block_source (b : Block) : b ∈ c.block.source := c.block_full.symm ▸ mem_univ b

theorem annulus_target (a : Annulus) : a ∈ c.annulus.target := c.annulus_onto.symm ▸ mem_univ a

theorem preimage_after : (c.replaceMap k) ⁻¹' c.block.target = c.annulus.source := by
  ext x
  change c.replaceMap k x ∈ c.block.target ↔ x ∈ c.annulus.source
  by_cases hx : x ∈ c.annulus.source
  · rw [c.replace_on k hx]
    exact iff_of_true (c.block.map_source (c.block_source _)) hx
  · have h' : F.parametrization x ∉ c.block.target := by
      rw [← c.preimage_block] at hx; exact hx
    simp [replace_off c k hx, hx, h']

/-- The compact region in the source where the parametrization can change. -/
def core : Set F.surface.carrier :=
  c.annulus.invFun '' (univ ×ˢ Icc (-1 : ℝ) 1)

theorem core_isCompact : IsCompact c.core := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply c.annulus.contMDiffOn_invFun.continuousOn.mono
  rw [c.annulus_onto]
  exact subset_univ _

theorem core_subset : c.core ⊆ c.annulus.source := by
  rintro x ⟨a, _, rfl⟩
  exact c.annulus.map_target (c.annulus_target a)

theorem replace_off_core {x : F.surface.carrier} (hx : x ∉ c.core) :
    c.replaceMap k x = F.parametrization x := by
  by_cases hy : x ∈ c.annulus.source
  · rw [c.replace_on k hy, c.on_annulus x hy]
    apply congrArg c.block.toFun
    apply k.annulus_agrees
    by_contra! h
    exact hx ⟨c.annulus x, ⟨mem_univ _, abs_le.mp h.le⟩, c.annulus.left_inv hy⟩
  · exact c.replace_off k hy

theorem replace_injective : Injective (c.replaceMap k) := by
  intro x y h
  have hxy : x ∈ c.annulus.source ↔ y ∈ c.annulus.source := by
    rw [← c.preimage_after k]
    exact (congrArg (· ∈ c.block.target) h).to_iff
  by_cases hx : x ∈ c.annulus.source
  · have hy := hxy.mp hx
    rw [c.replace_on k hx, c.replace_on k hy] at h
    exact c.annulus.toPartialEquiv.injOn hx hy (k.annulus_injective
      (c.block.toPartialEquiv.injOn (c.block_source _) (c.block_source _) h))
  · rw [c.replace_off k hx, c.replace_off k (mt hxy.mpr hx)] at h
    exact F.embedded.isEmbedding.injective h

/-- Locally in the block the replacement is a smooth ambient change of
coordinates of the old parametrization. The local changes may depend on the
transverse parameter. -/
theorem ambientGerm {x : F.surface.carrier} (hx : x ∈ c.annulus.source) :
    ∃ d : PartialDiffeomorph (𝓡 4) (𝓡 4) X.carrier X.carrier ∞,
      F.parametrization x ∈ d.source ∧ c.replaceMap k =ᶠ[𝓝 x] d ∘ F.parametrization := by
  obtain ⟨a, ha, he⟩ := k.localForm (c.annulus x).2
  let d := (c.block.symm.trans (circleTimes a)).trans c.block
  refine ⟨d, ?_, ?_⟩
  · rw [c.on_annulus x hx]
    change (_ ∈ c.block.target ∧ c.block.toPartialEquiv.symm (c.block _) ∈ (circleTimes a).source) ∧
      _ ∈ c.block.source
    rw [c.block.left_inv (c.block_source _)]
    exact ⟨⟨c.block.map_source (c.block_source _), mem_univ _, ha⟩, c.block_source _⟩
  · have hc := (c.annulus.contMDiffOn_toFun.continuousOn.continuousAt
      (c.annulus.open_source.mem_nhds hx)).snd
    filter_upwards [c.annulus.open_source.mem_nhds hx, hc.tendsto he] with y hy hk
    rw [c.replace_on k hy]
    change c.block (annulusMap k.arc (c.annulus y)) =
      c.block (circleTimes a (c.block.toPartialEquiv.symm (F.parametrization y)))
    rw [c.on_annulus y hy, c.block.left_inv (c.block_source _)]
    exact congrArg c.block.toFun (Prod.ext rfl hk)

theorem replace_isImmersion : IsImmersion (𝓡 2) (𝓡 4) ∞ (c.replaceMap k) := by
  let h := F.embedded.isImmersion
  apply IsImmersionOfComplement.isImmersion (F := h.complement)
  intro x
  by_cases hx : x ∈ c.annulus.source
  · obtain ⟨d, hd, he⟩ := c.ambientGerm k hx
    exact (postcomposePartial F.embedded.contMDiff.continuous
      (h.isImmersionOfComplement_complement x) d hd).congr_of_eventuallyEq he.symm
  · have hxc : x ∈ c.coreᶜ := fun hc => hx (c.core_subset hc)
    apply (h.isImmersionOfComplement_complement x).congr_of_eventuallyEq
    filter_upwards [c.core_isCompact.isClosed.isOpen_compl.mem_nhds hxc] with y hy
    exact (c.replace_off_core k hy).symm

theorem replace_isSmoothEmbedding : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (c.replaceMap k) :=
  ⟨c.replace_isImmersion k, ((c.replace_isImmersion k).contMDiff.continuous.isClosedEmbedding
    (c.replace_injective k)).isEmbedding⟩

/-- The new embedded surface is parametrized by exactly the original oriented
closed surface. -/
def replacement : SurfaceIn X where
  surface := F.surface
  parametrization := c.replaceMap k
  embedded := c.replace_isSmoothEmbedding k

end Coordinates
end EmbeddedSurfaces.Geometry.Rim
