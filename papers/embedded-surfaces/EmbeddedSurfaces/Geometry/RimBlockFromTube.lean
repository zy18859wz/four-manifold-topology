import EmbeddedSurfaces.Geometry.RimNormalUpdate

/-! Construction of an aligned ambient smooth rim block from an intrinsic
smooth annulus and a normal product tube smooth in both directions. -/
noncomputable section
open Set Topology Manifold Function
open scoped ContDiff Manifold
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.TubeBlock
variable {X : ClosedOriented 4} {F : SurfaceIn X}
local notation "S" => F.surface.carrier
local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)
variable (A : PartialDiffeomorph (𝓡 2) annulusModel F.surface.carrier Annulus ∞) (onto : A.target=univ)
    (D : ProductTube F.parametrization)
    (forward : ContMDiff SM (𝓡 4) ∞ D.chart)
    (backward : ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target)
    {k : LongArc} (s : Cutoff k)

private def scale : ℂ ≃ₜ ℂ where
  toFun z := s.d⁻¹ • z
  invFun z := s.d • z
  left_inv z := by simp [s.hd.ne']
  right_inv z := by simp [s.hd.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def split : OpenPartialHomeomorph Block (S × ℂ) :=
  (Homeomorph.prodAssoc Circle ℝ ℂ).symm.toOpenPartialHomeomorph.trans
    (A.symm.toOpenPartialHomeomorph.prod (scale s).toOpenPartialHomeomorph)

include onto in
private theorem split_full : (split (F:=F) A s).source=univ := by
  apply eq_univ_iff_forall.mpr
  intro q
  refine ⟨mem_univ _,?_,mem_univ _⟩
  change (q.1,q.2.1) ∈ A.target; rw [onto]; exact mem_univ _

private theorem split_target (q : S × ℂ) : q ∈ (split (F:=F) A s).target ↔ q.1 ∈ A.source :=
  ⟨fun h => h.1.1,fun h => ⟨⟨h,mem_univ _⟩,mem_univ _⟩⟩

private def splitDiff : PartialDiffeomorph blockModel SM Block (S × ℂ) ∞ where
  toPartialEquiv := (split (F:=F) A s).toPartialEquiv
  open_source := (split (F:=F) A s).open_source
  open_target := (split (F:=F) A s).open_target
  contMDiffOn_toFun := by
    let first : Block → Annulus := fun q => (q.1,q.2.1)
    have one : ContMDiff blockModel annulusModel ∞ first :=
      contMDiff_fst.prodMk ((contDiff_fst.contMDiff).comp contMDiff_snd)
    have two : ContDiff ℝ ∞ (fun q : Slice => s.d⁻¹ • q.2) := by fun_prop
    have inside : MapsTo first (split (F:=F) A s).source A.target := fun _ h => h.2.1
    exact (A.contMDiffOn_invFun.comp one.contMDiffOn inside).prodMk
      ((two.contMDiff.comp contMDiff_snd).contMDiffOn)
  contMDiffOn_invFun := by
    have az : ContMDiffOn SM annulusModel ∞ (fun q : S × ℂ => A q.1) (split (F:=F) A s).target :=
      A.contMDiffOn_toFun.comp contMDiffOn_fst (fun q h => (split_target (F:=F) A s q).mp h)
    have zz : ContMDiff SM 𝓘(ℝ,ℂ) ∞ (fun q : S × ℂ => s.d • q.2) :=
      (show ContDiff ℝ ∞ (fun z : ℂ => s.d • z) by fun_prop).contMDiff.comp contMDiff_snd
    exact (contMDiff_fst.comp_contMDiffOn az).prodMk
      ((contMDiff_snd.comp_contMDiffOn az).prodMk_space zz.contMDiffOn)

private def tubeDiff : PartialDiffeomorph SM (𝓡 4) (S × ℂ) X.carrier ∞ where
  toPartialEquiv := D.chart.toPartialEquiv
  open_source := D.chart.open_source
  open_target := D.chart.open_target
  contMDiffOn_toFun := forward.contMDiffOn
  contMDiffOn_invFun := backward

include A onto D forward backward s in
/-- Both ambient and intrinsic charts for the smooth replacement. The
hypotheses specify the annulus and tube individually. Their agreement and
the absence of extra sheets in the whole ambient block are proved. -/
def coordinates : Coordinates F where
  annulus := A
  annulus_onto := onto
  block := (splitDiff (F:=F) A s).trans (tubeDiff D forward backward)
  block_full := by
    apply eq_univ_iff_forall.mpr
    intro q
    constructor
    · change q ∈ (split (F:=F) A s).source
      rw [split_full (F:=F) A onto s]; exact mem_univ _
    · change _ ∈ D.chart.source
      rw [D.full]; exact mem_univ _
  preimage_block := by
    ext x
    have hx : (x,(0:ℂ)) ∈ D.chart.source := D.full ▸ mem_univ _
    have inv : D.chart.symm (F.parametrization x)=(x,(0:ℂ)) := by
      rw [←D.zero x,D.chart.left_inv hx]
    change (F.parametrization x ∈ D.chart.target ∧ D.chart.symm (F.parametrization x) ∈ (split (F:=F) A s).target) ↔ x ∈ A.source
    rw [inv,split_target]
    exact ⟨And.right,fun h => ⟨D.zero x ▸ D.chart.map_source hx,h⟩⟩
  on_annulus := by
    intro x hx
    change F.parametrization x=D.chart (A.symm (A x),s.d⁻¹ • (0:ℂ))
    rw [smul_zero]
    exact (D.zero x).symm.trans (congrArg (fun y : S => D.chart (y,0)) (A.left_inv hx).symm)

theorem aligned : NormalUpdate.Aligned (coordinates A onto D forward backward s) s D := by
  intro θ u z _ _
  change D.chart (A.symm (θ,u),z) = D.chart (A.symm (θ,u),s.d⁻¹ • (s.d • z))
  rw [smul_smul,inv_mul_cancel₀ s.hd.ne',one_smul]

end EmbeddedSurfaces.Geometry.Rim.TubeBlock
#print axioms EmbeddedSurfaces.Geometry.Rim.TubeBlock.coordinates
#print axioms EmbeddedSurfaces.Geometry.Rim.TubeBlock.aligned
