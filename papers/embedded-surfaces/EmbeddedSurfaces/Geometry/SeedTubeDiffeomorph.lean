import EmbeddedSurfaces.Geometry.SeedTubeSmooth
import EmbeddedSurfaces.Geometry.SeedDiskNeighborhood

/-! The round product tube has a smooth inverse near its entire core.
The three-dimensional inverse function calculation is shared with the
uniform-width construction through `Tube.translate_local`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.Tube
variable (g : ℕ)
private abbrev RI := 𝓘(ℝ,ℝ)
private abbrev SM := (𝓡 2).prod 𝓘(ℝ,ℂ)
private abbrev TM := (𝓡 2).prod RI
private abbrev HM := TM.prod RI

private def swapDiffeomorph :
    PartialDiffeomorph SM HM (surface g × ℂ) ((surface g × ℝ) × ℝ) ∞ where
  toPartialEquiv := (swap g).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := ((contMDiff_fst.prodMk
    (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd).neg).prodMk
    (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (contMDiff_snd.prodMk_space contMDiff_fst.snd.neg))).contMDiffOn

private def compressDiffeomorph (r : ℝ) (hr : 0<r) :
    PartialDiffeomorph TM TM (surface g × ℝ) (surface g × ℝ) ∞ where
  toPartialEquiv := (CompactCollar.compress (S:=surface g) r).toPartialEquiv
  open_source := (CompactCollar.compress r).open_source
  open_target := (CompactCollar.compress r).open_target
  contMDiffOn_toFun := (contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp
    contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun z h => by
      change z.2 ∈ Metric.ball (0:ℝ) r
      simpa only [OpenPartialHomeomorph.univBall_target (0:ℝ) hr] using h.2))

private def withHeight (P : PartialDiffeomorph TM 𝓘(ℝ,Space) (surface g × ℝ) Space ∞) :
    PartialDiffeomorph HM 𝓘(ℝ,Puncture.Four) ((surface g × ℝ) × ℝ) Puncture.Four ∞ where
  toPartialEquiv := (P.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ)).toPartialEquiv
  open_source := P.open_source.prod isOpen_univ
  open_target := P.open_target.prod isOpen_univ
  contMDiffOn_toFun := by
    apply ContMDiffOn.prodMk_space _ contMDiff_snd.contMDiffOn
    exact P.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun _ h => h.1)
  contMDiffOn_invFun := by
    apply ContMDiffOn.prodMk _ contDiff_snd.contMDiff.contMDiffOn
    exact P.symm.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

/-- At each point of the zero section the actual round tube is a local
diffeomorphism, for its specified signed normal coordinates. -/
theorem framed_localDiffeomorph (x : surface g) :
    IsLocalDiffeomorphAt SM (𝓡 4) ∞ (framed g p L).chart (x,0) := by
  obtain ⟨t,ht,he⟩ := translate_local g x
  let C := compressDiffeomorph g (width_exists g).choose (width_exists g).choose_spec.1
  let S := swapDiffeomorph g
  let P := t
  let G := (S.trans (withHeight g (C.trans P))).trans (DiskChart.roundChart p L)
  have hcomp : C (x,0) = (x,0) := by
    change (x,OpenPartialHomeomorph.univBall (0:ℝ) (width_exists g).choose 0) = (x,0)
    rw [OpenPartialHomeomorph.univBall_apply_zero]
  have cx : (x,0) ∈ C.source := ⟨mem_univ _,by simp⟩
  have hx : (x,0) ∈ (C.trans P).source := by
    refine ⟨cx,?_⟩
    change C (x,0) ∈ P.source
    rwa [hcomp]
  have sw : S (x,0) = ((x,0),0) := by change ((x,-(0:ℂ).im),(0:ℂ).re) = _; simp
  have ws : S (x,0) ∈ (withHeight g (C.trans P)).source := by rw [sw]; exact ⟨hx,mem_univ _⟩
  refine ⟨G,⟨⟨mem_univ _,ws⟩,show _ ∈ (Rim.puncture p L).target by simp⟩,?_⟩
  intro z hz
  have hz' : C ((S z).1) ∈ P.source := hz.1.2.1.2
  change (Rim.puncture p L).symm (translate g (C (S z).1),(S z).2) =
    (Rim.puncture p L).symm (P (C (S z).1),(S z).2)
  rw [he hz']

/-- An open neighborhood of the whole embedded core on which the inverse
of the specified tube chart is smooth in the intrinsic surface coordinates. -/
theorem framed_inverse_neighborhood :
    ∃ U : Set (StandardSphere 4), IsOpen U ∧ range (roundMap p L g) ⊆ U ∧
      U ⊆ (framed g p L).chart.target ∧ ContMDiffOn (𝓡 4) SM ∞ (framed g p L).chart.symm U := by
  let D := framed g p L
  let h (x : surface g) := framed_localDiffeomorph g p L x
  let V (x : surface g) := (h x).localInverse.source
  refine ⟨⋃ x, V x,isOpen_iUnion (fun x => (h x).localInverse.open_source),?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    apply mem_iUnion_of_mem x
    rw [← D.zero]
    exact (h x).localInverse_mem_source
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    rw [← (h x).localInverse_right_inv hx]
    exact D.chart.map_source (D.full ▸ mem_univ _)
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    have eqn : EqOn D.chart.symm (h x).localInverse (V x) := by
      intro z hz
      exact (congrArg D.chart.symm ((h x).localInverse_right_inv hz).symm).trans
        (D.chart.left_inv (D.full ▸ mem_univ _))
    have hs := ((h x).contMDiffOn_localInverse.congr eqn).contMDiffAt
      ((h x).localInverse.open_source.mem_nhds hx)
    exact hs.contMDiffWithinAt

end EmbeddedSurfaces.Geometry.Seed.Tube
#print axioms EmbeddedSurfaces.Geometry.Seed.Tube.framed_localDiffeomorph
#print axioms EmbeddedSurfaces.Geometry.Seed.Tube.framed_inverse_neighborhood
