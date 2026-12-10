import EmbeddedSurfaces.Geometry.Statements
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The open local model of untwisted rim surgery. The first coordinate runs around
the surgery curve, the real coordinate runs across the annulus, and the complex
coordinate is normal to it. -/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

abbrev Slice := ℝ × ℂ
abbrev Annulus := Circle × ℝ
abbrev Block := Circle × Slice
abbrev sliceModel := 𝓘(ℝ, Slice)
abbrev annulusModel := (𝓡 1).prod 𝓘(ℝ, ℝ)
abbrev blockModel := (𝓡 1).prod sliceModel

def straight (t : ℝ) : Slice := (t, 0)
def annulusMap (k : ℝ → Slice) (a : Annulus) : Block := (a.1, k a.2)

/-- A parametrized long arc with smooth local straightening maps. The local maps
are independent at distinct points. No global ambient straightening is required. -/
structure LongArc where
  arc : ℝ → Slice
  injective : Injective arc
  straightOutside : ∀ t, 1 ≤ |t| → arc t = straight t
  localForm : ∀ t, ∃ d : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞,
    straight t ∈ d.source ∧ arc =ᶠ[𝓝 t] d ∘ straight

def straightArc : LongArc where
  arc := straight
  injective := fun _ _ h => congrArg Prod.fst h
  straightOutside := fun _ _ => rfl
  localForm _ := ⟨(Diffeomorph.refl sliceModel Slice ∞).toPartialDiffeomorph,
    Set.mem_univ _, Filter.EventuallyEq.rfl⟩

/-- A slice coordinate change constant in the surgery-circle parameter. -/
def circleTimes (d : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞) :
    PartialDiffeomorph blockModel blockModel Block Block ∞ where
  toPartialEquiv := (PartialEquiv.refl Circle).prod d.toPartialEquiv
  open_source := isOpen_univ.prod d.open_source
  open_target := isOpen_univ.prod d.open_target
  contMDiffOn_toFun := contMDiff_id.contMDiffOn.prodMap d.contMDiffOn_toFun
  contMDiffOn_invFun := contMDiff_id.contMDiffOn.prodMap d.contMDiffOn_invFun

theorem LongArc.continuous (k : LongArc) : Continuous k.arc := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨d, ht, he⟩ := k.localForm t
  exact ((d.contMDiffOn_toFun.continuousOn.continuousAt
    (d.open_source.mem_nhds ht)).comp (show ContinuousAt straight t from
    continuousAt_id.prodMk continuousAt_const)).congr he.symm

theorem LongArc.annulus_injective (k : LongArc) : Injective (annulusMap k.arc) := by
  intro x y h
  exact Prod.ext (congrArg (fun b : Block => b.1) h) (k.injective (congrArg (fun b : Block => b.2) h))

theorem LongArc.annulus_continuous (k : LongArc) : Continuous (annulusMap k.arc) :=
  continuous_fst.prodMk (k.continuous.comp continuous_snd)

/-- A single radial bound controls both the changed parameter interval and its
image. Norm on the slice is the maximum of its longitudinal and normal norms. -/
theorem LongArc.exists_cutoff (k : LongArc) : ∃ R : ℝ, 1 < R ∧
    ∀ t, |t| ≤ 1 → ‖k.arc t‖ < R := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    k.continuous.continuousOn
  exact ⟨max 1 C + 1, by linarith [le_max_left (1 : ℝ) C], fun t ht => by
    have := hC t (abs_le.mp ht)
    linarith [le_max_right (1 : ℝ) C]⟩

theorem LongArc.annulus_agrees (k : LongArc) {a : Annulus} (h : 1 ≤ |a.2|) :
    annulusMap k.arc a = annulusMap straight a := by
  simp [annulusMap, k.straightOutside a.2 h]

theorem annulus_mem_range_iff (k : ℝ → Slice) (b : Block) :
    b ∈ range (annulusMap k) ↔ b.2 ∈ range k := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.2, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨(b.1, t), Prod.ext rfl ht⟩

/-- Open complement of the actual product annulus, including the projection to
the circle and the particular point in the three-dimensional slice. -/
def productComplement (k : ℝ → Slice) :
    ((range (annulusMap k))ᶜ : Set Block) ≃ₜ Circle × ((range k)ᶜ : Set Slice) where
  toFun p := (p.val.1, ⟨p.val.2, fun h => p.property ((annulus_mem_range_iff k _).2 h)⟩)
  invFun p := ⟨(p.1, p.2.val), fun h => p.2.property ((annulus_mem_range_iff k _).1 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

end EmbeddedSurfaces.Geometry.Rim
