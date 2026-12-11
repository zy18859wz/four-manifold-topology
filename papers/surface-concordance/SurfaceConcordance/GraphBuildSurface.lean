import SurfaceConcordance.GraphBuildGlue
import SurfaceConcordance.KleinCores
import Mathlib.Topology.TietzeExtension

/-! A square-punctured torus doubled along the rim of the square.
The annulus at longitude zero lies on one side of the double.
Coordinates are cycles of length one. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set
open Klein (Ann)

abbrev Cycle := UnitAddCircle
def ang : C(ℝ,Cycle) := ⟨_,AddCircle.continuous_mk' (1:ℝ)⟩
def innerArc : Set Cycle := ang '' Icc (-1/4:ℝ) (1/4)
def farArc : Set Cycle := ang '' Icc (1/4:ℝ) (3/4)
def points : Set Cycle := {ang (1/4),ang (3/4)}

def puncture : Set (Cycle × Cycle) := (innerArc ×ˢ univ) ∪ (univ ×ˢ innerArc)
def rimSet : Set (Cycle × Cycle) := (points ×ˢ farArc) ∪ (farArc ×ˢ points)

theorem points_between : points ⊆ innerArc ∩ farArc := by
  rintro p (rfl|h)
  · exact ⟨⟨1/4,by norm_num,rfl⟩,⟨1/4,by norm_num,rfl⟩⟩
  · rw [mem_singleton_iff] at h
    subst p
    refine ⟨⟨-1/4,by norm_num,?_⟩,⟨3/4,by norm_num,rfl⟩⟩
    change (((-1/4:ℝ)):Cycle) = ((3/4:ℝ):Cycle)
    rw [show (3/4:ℝ) = (↑(1:ℤ):ℝ) + -1/4 by norm_num, Klein.int_shift]

theorem rim_subset : rimSet ⊆ puncture := by
  rintro p (h|h)
  · exact .inl ⟨(points_between h.1).1,mem_univ _⟩
  · exact .inr ⟨mem_univ _,(points_between h.2).1⟩

abbrev Tile := ↥puncture
abbrev Rim := ↥rimSet

instance tile_compact : CompactSpace Tile := by
  have hc : IsCompact innerArc := isCompact_Icc.image ang.continuous
  exact isCompact_iff_compactSpace.mp ((hc.prod isCompact_univ).union (isCompact_univ.prod hc))

instance rim_compact : CompactSpace Rim := by
  have hc : IsCompact farArc := isCompact_Icc.image ang.continuous
  have hp : IsCompact points := (finite_singleton _ |>.insert _).isCompact
  exact isCompact_iff_compactSpace.mp ((hp.prod hc).union (hc.prod hp))

instance rim_nonempty : Nonempty Rim :=
  ⟨⟨(ang (1/4),ang (1/4)), .inl ⟨by simp [points],⟨1/4,by norm_num,rfl⟩⟩⟩⟩

instance tile_path : PathConnectedSpace Tile := by
  have hc : IsPathConnected innerArc :=
    ((convex_Icc (-1/4:ℝ) (1/4)).isPathConnected (nonempty_Icc.mpr (by norm_num))).image
      ang.continuous
  have h : ang 0 ∈ innerArc := ⟨0,by norm_num,rfl⟩
  exact isPathConnected_iff_pathConnectedSpace.mp <|
    (hc.prod isPathConnected_univ).union (isPathConnected_univ.prod hc)
      ⟨(ang 0,ang 0),⟨h,mem_univ _⟩,⟨mem_univ _,h⟩⟩

def rimIn : C(Rim,Tile) :=
  ⟨fun z => ⟨z.1,rim_subset z.2⟩,continuous_subtype_val.subtype_mk _⟩

def doubleTile : Seam Rim Tile Tile :=
  ⟨rimIn,rimIn,fun _ _ h => Subtype.ext (congrArg (fun z : Tile => z.val) h),
    fun _ _ h => Subtype.ext (congrArg (fun z : Tile => z.val) h)⟩

abbrev Surface := doubleTile.Space
def foldTile : C(Surface,Tile) :=
  doubleTile.descend (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl)

def offset : C(I,ℝ) := ⟨fun r => ((r:ℝ)-1/2)/4,by fun_prop⟩
def longitude : C(I,Cycle) := ang.comp offset

theorem offset_bounds (t : I) : offset t ∈ Icc (-1/8:ℝ) (1/8) := by
  change ((t:ℝ)-1/2)/4 ∈ Icc _ _
  constructor <;> linarith [t.property.1,t.property.2]

theorem longitude_inj : Function.Injective longitude := by
  have b (t : I) : offset t ∈ Ico (-1/2:ℝ) (-1/2+1) := by
    constructor <;> linarith [(offset_bounds t).1,(offset_bounds t).2]
  intro s t h
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:= -1/2) (p:=1) (b s) (b t)).mp h
  change ((s:ℝ)-1/2)/4 = ((t:ℝ)-1/2)/4 at e
  exact Subtype.ext (by linarith)

theorem longitude_zero : longitude Concat.mid = 0 := by
  change ((((1:ℝ)/2-1/2)/4:ℝ):Cycle) = 0
  norm_num

def parallels : C(Ann,Cycle × Cycle) :=
  ⟨fun z => (longitude z.1,z.2),(longitude.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem parallels_inj : Function.Injective parallels := fun _ _ h =>
  Prod.ext (longitude_inj (congrArg (fun z : Cycle × Cycle => z.1) h))
    (congrArg (fun z : Cycle × Cycle => z.2) h)

def annularTile : C(Ann,Tile) :=
  ⟨fun z => ⟨parallels z, .inl ⟨⟨offset z.1,by
    constructor <;> linarith [(offset_bounds z.1).1,(offset_bounds z.1).2],rfl⟩,mem_univ _⟩⟩,
    parallels.continuous.subtype_mk _⟩

def annular : C(Ann,Surface) := doubleTile.L.comp annularTile

theorem annular_closed : IsClosedEmbedding annular :=
  annular.continuous.isClosedEmbedding (fun _ _ h =>
    parallels_inj (congrArg Subtype.val (doubleTile.inj_left h)))

def longitudinal : C(Surface,Cycle) :=
  ⟨fun x => (foldTile x).1.2,(continuous_subtype_val.comp foldTile.continuous).snd⟩

theorem longitudinal_annular (z : Ann) : longitudinal (annular z) = z.2 := rfl

theorem real_extension : ∃ d : C(Surface,ℝ), ∀ z, d (annular z) = offset z.1 := by
  obtain ⟨d,h⟩ := (offset.comp (ContinuousMap.fst : C(Ann,I))).exists_extension' annular_closed
  exact ⟨d,fun z => congrFun h z⟩

def transverse : C(Surface,ℝ) := real_extension.choose
theorem transverse_annular (z : Ann) : transverse (annular z) = offset z.1 :=
  real_extension.choose_spec z
end SurfaceConcordance.GraphBuild

