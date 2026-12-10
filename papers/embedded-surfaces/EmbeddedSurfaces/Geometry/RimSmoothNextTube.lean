import EmbeddedSurfaces.Geometry.RimNormalUpdate
import EmbeddedSurfaces.Geometry.SmoothTubeShrink
import EmbeddedSurfaces.Geometry.SmoothNormalGauge
import EmbeddedSurfaces.Geometry.SmoothInverseGauge

/-! Smooth product tubular neighborhoods after an aligned rim replacement.
The crossing parallel is homotopic, in the actual new complement, to the
constant unit section of the smooth tube. -/
noncomputable section
open Set Function Filter Topology ContinuousMap Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "S" => F.surface.carrier
local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)
local notation "A" => c.annulus
local notation "B" => c.block
variable (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
variable (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)

private def splitCoordinates : PartialDiffeomorph SM blockModel (S × ℂ) Block ∞ := by
  let E := ((A).toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℂ)).trans
    (Homeomorph.prodAssoc Circle ℝ ℂ).toOpenPartialHomeomorph
  refine {
    toPartialEquiv := E.toPartialEquiv
    open_source := E.open_source
    open_target := E.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · have az : ContMDiffOn SM annulusModel ∞ (fun p : S × ℂ => A p.1) E.source :=
      (A).contMDiffOn_toFun.comp contMDiffOn_fst (fun _ hp => hp.1.1)
    exact (contMDiff_fst.comp_contMDiffOn az).prodMk ((contMDiff_snd.comp_contMDiffOn az).prodMk_space contMDiffOn_snd)
  · let first : Block → Annulus := fun p => (p.1,p.2.1)
    have u : ContMDiff blockModel annulusModel ∞ first :=
      contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)
    have maps : MapsTo first E.target (A).target := fun _ hp => hp.2.1
    exact ((A).contMDiffOn_invFun.comp u.contMDiffOn maps).prodMk
      ((contDiff_snd.contMDiff.comp contMDiff_snd).contMDiffOn)

private def framedCoordinates : PartialDiffeomorph blockModel blockModel Block Block ∞ := by
  let p := (OpenPartialHomeomorph.refl Circle).prod T.tube.toOpenPartialHomeomorph
  refine {
    toPartialEquiv := p.toPartialEquiv
    open_source := p.open_source
    open_target := p.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · exact contMDiffOn_fst.prodMk (T.tube.contMDiffOn_toFun.comp contMDiffOn_snd (fun _ (hz : _ ∈ p.source) => hz.2))
  · exact contMDiffOn_fst.prodMk (T.tube.contMDiffOn_invFun.comp contMDiffOn_snd (fun _ (hz : _ ∈ p.target) => hz.2))

private theorem local_from_chart (Q : PartialDiffeomorph SM (𝓡 4) (S × ℂ) X.carrier ∞)
    {U : Set (S × ℂ)} (op : IsOpen U) {x : S × ℂ} (hx : x∈U) (hq : x∈Q.source)
    {φ : S × ℂ → X.carrier} (equal : EqOn φ Q U) : IsLocalDiffeomorphAt SM (𝓡 4) ∞ φ x := by
  let E := Q.toOpenPartialHomeomorph.restr U
  let e : PartialDiffeomorph SM (𝓡 4) (S × ℂ) X.carrier ∞ := {
    toPartialEquiv := E.toPartialEquiv
    open_source := E.open_source
    open_target := E.open_target
    contMDiffOn_toFun := Q.contMDiffOn_toFun.mono (fun _ hv => hv.1)
    contMDiffOn_invFun := Q.contMDiffOn_invFun.mono (fun _ hv => hv.1) }
  exact ⟨e,⟨hq,mem_interior_iff_mem_nhds.mpr (op.mem_nhds hx)⟩,fun _ hx => equal (interior_subset hx.2)⟩

include h fwd rev in
theorem smooth_replacement_germ (x : S) : IsLocalDiffeomorphAt SM (𝓡 4) ∞ (germ c s D T) (x,0) := by
  rcases germ_coordinate_cases c s D T h x with ⟨U,op,mem,e⟩ | ⟨ha,U,op,mem,e⟩
  · let Q : PartialDiffeomorph SM (𝓡 4) (S × ℂ) X.carrier ∞ := {
      toPartialEquiv := D.chart.toPartialEquiv
      open_source := D.chart.open_source
      open_target := D.chart.open_target
      contMDiffOn_toFun := fwd.contMDiffOn
      contMDiffOn_invFun := rev }
    exact local_from_chart Q op mem (D.full ▸ mem_univ _) e
  · let Q := ((splitCoordinates c).trans (framedCoordinates s T)).trans B
    apply local_from_chart Q op mem _ e
    refine ⟨⟨⟨⟨ha,mem_univ _⟩,mem_univ _⟩,mem_univ _,?_⟩,c.block_source _⟩
    change ((A x).2,(0:ℂ))∈T.tube.source
    rw [T.domain]
    exact ⟨mem_univ _,Metric.mem_ball_self (by norm_num)⟩

include h fwd rev in
/-- The constant unit direction of the displayed smooth tube gives the
geometrically computed crossing parallel, with its homotopy in the new
complement. Choosing any point of the surface gives the common basing track. -/
theorem smooth_next_tube :
    ∃ K : ProductTube (c.replaceMap k), ContMDiff SM (𝓡 4) ∞ K.chart ∧
      ContMDiffOn (𝓡 4) SM ∞ K.chart.symm K.chart.target ∧
      Nonempty ((sectionMap c s D T h).Homotopy (K.unitSection (ContinuousMap.const _ 1))) := by
  obtain ⟨K,forward,backward⟩ := ProductTube.smooth_of_germ (𝓡 2) (𝓡 4) _ _
    (c.replace_injective k) (zero c s D T h) (smooth_replacement_germ c s D T h fwd rev)
  obtain ⟨v,⟨H⟩⟩ := normal_in c s D T h K
  obtain ⟨u,sm,⟨phase⟩⟩ := SmoothNormalGauge.representative (n:=2) v
  refine ⟨K.reframe u,K.reframe_smooth forward sm,K.reframe_inverse_smooth u backward sm,?_⟩
  rw [K.reframe_section]
  exact ⟨H.trans (K.gaugeTrack phase)⟩
end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.smooth_replacement_germ
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.smooth_next_tube
