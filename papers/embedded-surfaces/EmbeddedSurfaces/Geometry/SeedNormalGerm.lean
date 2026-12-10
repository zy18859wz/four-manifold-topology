import EmbeddedSurfaces.Geometry.SeedDiskSection
import EmbeddedSurfaces.Geometry.SeedTube
import EmbeddedSurfaces.Geometry.SeedTubeSmooth
import EmbeddedSurfaces.Geometry.LocalProductTube

/-! A full product-tube germ on the preliminary surface. The round tube is
modified by genuine changes of ambient coordinates near the original annuli.
The framed straight ends identify these germs with the identity off compact
sets in the disjoint disk blocks. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.NormalGerm
open Rim DiskChart DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
local notation "X" => StandardSphere 4
local notation "B" => fun i : Fin g => block i p L
local notation "A" => fun i : Fin g => diskAnnulus i p L

private def scale (i : Fin g) : ℂ ≃ₜ ℂ where
  toFun z := (s i).d⁻¹ • z
  invFun z := (s i).d • z
  left_inv z := by simp [smul_smul,(s i).hd.ne']
  right_inv z := by simp [smul_smul,(s i).hd.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def chart (i : Fin g) : OpenPartialHomeomorph X X :=
  let sl := ((Homeomorph.refl ℝ).prodCongr (scale a s i)).toOpenPartialHomeomorph.trans (T i).tube.toOpenPartialHomeomorph
  ((B i).symm.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl Circle).prod sl)).trans (B i).toOpenPartialHomeomorph

private def bounds (i : Fin g) : Set Block :=
  univ ×ˢ (Icc (-(s i).d) (s i).d) ×ˢ Metric.closedBall 0 (s i).d

private def patch (i : Fin g) := B i '' (bounds a s i)
private theorem patch_in (i : Fin g) : patch p L a s i ⊆ (B i).target := by
  rintro _ ⟨b,_,rfl⟩
  exact (B i).map_source (block_full i p L ▸ mem_univ b)

private theorem closed_patches : IsClosed (⋃ i,patch p L a s i) := by
  apply isClosed_iUnion_of_finite
  intro i
  exact ((isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) _))).image
    (continuousOn_univ.mp (block_full i p L ▸ (B i).contMDiffOn_toFun.continuousOn))).isClosed

private def modify (y : X) : X := by
  classical
  exact if h : ∃ i, y ∈ patch p L a s i then chart p L a s T h.choose y else y

private theorem scale_small (i : Fin g) {z : ℂ} (hz : ‖z‖ < (s i).d) :
    ‖(s i).d⁻¹ • z‖ < 2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (s i).hd),← div_eq_inv_mul]
  exact (div_lt_one (s i).hd |>.mpr hz).trans (by norm_num)

private theorem chart_mem (i : Fin g) {y : X} (hy : y ∈ (B i).target)
    (hz : ‖((B i).symm y).2.2‖ < (s i).d) : y ∈ (chart p L a s T i).source := by
  refine ⟨⟨hy,mem_univ _,mem_univ _,?_⟩,block_full i p L ▸ mem_univ _⟩
  change (((B i).symm y).2.1,(s i).d⁻¹ • ((B i).symm y).2.2) ∈ (T i).tube.source
  rw [(T i).domain]
  exact ⟨mem_univ _,by simpa [Metric.mem_ball] using scale_small a s i hz⟩

private theorem modify_in (i : Fin g) {y : X} (hy : y ∈ (B i).target)
    (hz : ‖((B i).symm y).2.2‖ < (s i).d) : modify p L a s T y = chart p L a s T i y := by
  classical
  unfold modify
  split_ifs with h
  · have he : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (disjoint_targets _ p L ne) (patch_in p L a s _ h.choose_spec) hy
    rw [he]
  · let b := (B i).symm y
    have far : (s i).d ≤ |b.2.1| := by
      by_contra! bad
      apply h
      exact ⟨i,b,⟨mem_univ _,abs_le.mp bad.le,by simpa [Metric.mem_closedBall,b] using hz.le⟩,(B i).right_inv hy⟩
    change y = B i (b.1,(T i).tube (b.2.1,(s i).d⁻¹ • b.2.2))
    rw [(T i).ends _ far _ (scale_small a s i hz),smul_smul,mul_inv_cancel₀ (s i).hd.ne',one_smul]
    exact ((B i).right_inv hy).symm

private theorem old_zero (i : Fin g) {y : X} (hy : y ∈ (B i).target) (hyf : y ∈ range (roundMap p L g)) :
    ((B i).symm y).2.2 = 0 :=
  (block_meets i p L _).mp (Eq.mpr (congrArg (fun z : X => z ∈ range (roundMap p L g)) ((B i).right_inv hy)) hyf)

private theorem local_change : IsLocalHomeomorphOn (modify p L a s T) (range (roundMap p L g)) := by
  apply IsLocalHomeomorphOn.mk
  intro y hyf
  by_cases h : y ∈ ⋃ i,patch p L a s i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    let U := (B i).target ∩ (B i).symm ⁻¹' {b : Block | ‖b.2.2‖ < (s i).d}
    have op : IsOpen U := (B i).symm.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
    have hy := patch_in p L a s i hi
    have hz : ‖((B i).symm y).2.2‖ < (s i).d := by rw [old_zero p L i hy hyf,norm_zero]; exact (s i).hd
    refine ⟨(chart p L a s T i).restr U,⟨chart_mem p L a s T i hy hz,mem_interior_iff_mem_nhds.mpr (op.mem_nhds (show y ∈ U from ⟨hy,hz⟩))⟩,?_⟩
    intro z ham
    have hz : z ∈ U := interior_subset ham.2
    exact modify_in p L a s T i hz.1 hz.2
  · let U := (⋃ i,patch p L a s i)ᶜ
    have op := (closed_patches p L a s).isOpen_compl
    refine ⟨OpenPartialHomeomorph.ofSet U op,h,?_⟩
    intro z hz
    have out : ¬ ∃ i, z ∈ patch p L a s i := fun e => hz (mem_iUnion.mpr e)
    simp [modify,out,OpenPartialHomeomorph.ofSet]

private theorem trace (x : surface g) : modify p L a s T (roundMap p L g x) = preliminary p L a x := by
  classical
  by_cases h : ∃ i : Fin g, roundMap p L g x ∈ (B i).target
  · obtain ⟨i,hi⟩ := h
    let c := A i x
    have e : roundMap p L g x = B i (annulusMap straight c) :=
      annulusOfBlock_compatible _ _ _ _ _ hi
    have inv : (B i).symm (roundMap p L g x) = annulusMap straight c := by
      rw [e]; exact (B i).left_inv (block_full i p L ▸ mem_univ _)
    rw [modify_in p L a s T i hi (by rw [old_zero p L i hi ⟨x,rfl⟩,norm_zero]; exact (s i).hd)]
    change B i (((B i).symm (roundMap p L g x)).1,(T i).tube (((B i).symm (roundMap p L g x)).2.1,
      (s i).d⁻¹ • ((B i).symm (roundMap p L g x)).2.2)) = _
    rw [inv]
    change B i (c.1,(T i).tube (c.2,(s i).d⁻¹ • (0:ℂ))) = _
    rw [smul_zero,(T i).center,← DiskSection.preliminary_annulus p L a i c]
    exact congrArg (preliminary p L a) ((A i).left_inv hi)
  · have untouched := Bare.iterate_off (fun i => B i) a (roundMap p L g) (List.finRange g)
      x (fun i _ hi => h ⟨i,hi⟩)
    have out : ¬ ∃ i, roundMap p L g x ∈ patch p L a s i := fun ⟨i,hi⟩ => h ⟨i,patch_in p L a s _ hi⟩
    simp only [modify,dite_eq_right out]
    exact untouched.symm

/-- Modify the original round tubular chart by the above knotted coordinate
germs, on every original disk at once. -/
def germ (q : surface g × ℂ) : X := modify p L a s T ((Tube.framed g p L).chart q)

theorem germ_zero (x : surface g) : germ p L a s T (x,0) = preliminary p L a x := by
  unfold germ; rw [(Tube.framed g p L).zero]; exact trace p L a s T x

theorem germ_local : IsLocalHomeomorphOn (germ p L a s T) (univ ×ˢ ({0} : Set ℂ)) := by
  let D := Tube.framed g p L
  have h : IsLocalHomeomorphOn D.chart (univ ×ˢ ({0} : Set ℂ)) :=
    fun _ _ => ⟨D.chart,D.full ▸ mem_univ _,rfl⟩
  apply (local_change p L a s T).comp h
  rintro ⟨x,z⟩ ⟨_,hz⟩
  obtain rfl : z=0 := hz
  exact ⟨x,(D.zero x).symm⟩

/-- A full product tubular neighborhood of the actual preliminary embedded
surface, constructed from its framed long-arc data. -/
def productTube : ProductTube (preliminary p L a) :=
  ProductTube.ofLocal _ (germ p L a s T) (preliminary_embedding p L a).isEmbedding.injective
    (germ_zero p L a s T) (germ_local p L a s T)

private def working (i : Fin g) : Set X :=
  (B i).target ∩ (B i).symm ⁻¹' {b : Block | ‖b.2.2‖ < (s i).d}

private theorem working_open (i : Fin g) : IsOpen (working p L a s i) :=
  (B i).symm.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)

private theorem smooth_on_block (i : Fin g) {y : X} (hy : y ∈ working p L a s i) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (modify p L a s T) y := by
  let v := (B i).symm y
  let f : Slice → Slice := fun q => (q.1,(s i).d⁻¹ • q.2)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hu : f v.2 ∈ (T i).tube.source := by
    rw [(T i).domain]
    exact ⟨mem_univ _,by simpa only [Metric.mem_ball,dist_zero_right] using scale_small a s i hy.2⟩
  have hB := (B i).symm.contMDiffOn_toFun.contMDiffAt ((B i).open_target.mem_nhds hy.1)
  have hT := (T i).tube.contMDiffOn_toFun.contMDiffAt ((T i).tube.open_source.mem_nhds hu)
  have h₁ : ContMDiffAt (𝓡 4) (𝓡 1) ∞ (fun z => ((B i).symm z).1) y :=
    contMDiffAt_fst.comp y hB
  have h₂ : ContMDiffAt (𝓡 4) sliceModel ∞ (fun z => (T i).tube (f ((B i).symm z).2)) y :=
    hT.comp y (hf.contMDiff.contMDiffAt.comp y (contMDiffAt_snd.comp y hB))
  have h := (B i).contMDiffOn_toFun.contMDiffAt ((B i).open_source.mem_nhds
    (block_full i p L ▸ mem_univ (v.1,(T i).tube (f v.2))))
  apply (h.comp y (h₁.prodMk h₂)).congr_of_eventuallyEq
  filter_upwards [(working_open p L a s i).mem_nhds hy] with z hz
  exact modify_in p L a s T i hz.1 hz.2

/-- The locally patched framed map is smooth on one open neighborhood of
the entire zero section, even across the two straight-end interfaces. -/
theorem smooth_germ_neighborhood :
    ∃ U : Set (surface g × ℂ), IsOpen U ∧ (∀ x, (x,0) ∈ U) ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ (germ p L a s T) U := by
  let W := (⋃ i,patch p L a s i)ᶜ ∪ ⋃ i,working p L a s i
  have op : IsOpen W := (closed_patches p L a s).isOpen_compl.union (isOpen_iUnion (working_open p L a s))
  let F := (Tube.framed g p L).chart
  have smooth := Tube.framed_smooth g p L
  refine ⟨F ⁻¹' W,op.preimage smooth.continuous,?_,?_⟩
  · intro x
    change F (x,0) ∈ W
    rw [show F (x,0)=roundMap p L g x from (Tube.framed g p L).zero x]
    by_cases h : roundMap p L g x ∈ ⋃ i,patch p L a s i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hy := patch_in p L a s i hi
      right; refine mem_iUnion.mpr ⟨i,hy,?_⟩
      change ‖((B i).symm (roundMap p L g x)).2.2‖ < (s i).d
      rw [old_zero p L i hy ⟨x,rfl⟩,norm_zero]; exact (s i).hd
    · exact Or.inl h
  · intro w hw
    have h : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (modify p L a s T) (F w) := by
      rcases (show F w ∈ W from hw) with hout|hin
      · apply (contMDiffAt_id (I:=𝓡 4)).congr_of_eventuallyEq
        filter_upwards [(closed_patches p L a s).isOpen_compl.mem_nhds hout] with z hz
        have h : ¬ ∃ i, z ∈ patch p L a s i := fun e => hz (mem_iUnion.mpr e)
        simp [modify,h]
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hin
        exact smooth_on_block p L a s T i hi
    exact (h.comp w smooth.contMDiffAt).contMDiffWithinAt


private def scalarDiff (i : Fin g) : Slice ≃ₘ⟮sliceModel,sliceModel⟯ Slice where
  toFun q := (q.1,(s i).d⁻¹ • q.2)
  invFun q := (q.1,(s i).d • q.2)
  left_inv q := Prod.ext rfl (by simp [(s i).hd.ne'])
  right_inv q := Prod.ext rfl (by simp [(s i).hd.ne'])
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun q : Slice => (q.1,(s i).d⁻¹ • q.2)) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun q : Slice => (q.1,(s i).d • q.2)) by fun_prop).contMDiff

private def knotPair (i : Fin g) : PartialDiffeomorph blockModel blockModel Block Block ∞ := by
  let d := (scalarDiff a s i).toPartialDiffeomorph.trans (T i).tube
  let P := (OpenPartialHomeomorph.refl Circle).prod d.toOpenPartialHomeomorph
  refine {toPartialEquiv:=P.toPartialEquiv,open_source:=P.open_source,open_target:=P.open_target,
          contMDiffOn_toFun:=?_,contMDiffOn_invFun:=?_}
  · exact contMDiffOn_fst.prodMk (d.contMDiffOn_toFun.comp contMDiffOn_snd (fun x (h : x ∈ P.source) => h.2))
  · exact contMDiffOn_fst.prodMk (d.contMDiffOn_invFun.comp contMDiffOn_snd (fun x (h : x ∈ P.target) => h.2))

private theorem locally_modify {y : X} (inImage : y ∈ range (roundMap p L g)) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (modify p L a s T) y := by
  by_cases h : y ∈ ⋃ i,patch p L a s i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    let U := working p L a s i
    let K := ((B i).symm.trans (knotPair a s T i)).trans (B i)
    have hy := patch_in p L a s i hi
    have hz : ‖((B i).symm y).2.2‖ < (s i).d := by
      rw [old_zero p L i hy inImage,norm_zero]; exact (s i).hd
    have hK : y ∈ K.source := by
      refine ⟨⟨hy,mem_univ _,mem_univ _,?_⟩,block_full i p L ▸ mem_univ _⟩
      change (((B i).symm y).2.1,(s i).d⁻¹ • ((B i).symm y).2.2) ∈ (T i).tube.source
      rw [(T i).domain]; exact ⟨mem_univ _,by simpa [Metric.mem_ball] using scale_small a s i hz⟩
    let E := K.toOpenPartialHomeomorph.restr U
    let Q : PartialDiffeomorph (𝓡 4) (𝓡 4) X X ∞ := {
      toPartialEquiv:=E.toPartialEquiv,open_source:=E.open_source,open_target:=E.open_target,
      contMDiffOn_toFun:=K.contMDiffOn_toFun.mono (fun _ h => h.1),
      contMDiffOn_invFun:=K.contMDiffOn_invFun.mono (fun _ h => h.1) }
    refine ⟨Q,⟨hK,mem_interior_iff_mem_nhds.mpr ((working_open p L a s i).mem_nhds ⟨hy,hz⟩)⟩,?_⟩
    intro z hu
    have hh : z ∈ U := interior_subset hu.2
    exact modify_in p L a s T i hh.1 hh.2
  · let U := (⋃ i,patch p L a s i)ᶜ
    let E := OpenPartialHomeomorph.ofSet U (closed_patches p L a s).isOpen_compl
    let Q : PartialDiffeomorph (𝓡 4) (𝓡 4) X X ∞ := {
      toPartialEquiv:=E.toPartialEquiv,open_source:=E.open_source,open_target:=E.open_target,
      contMDiffOn_toFun:=contMDiffOn_id,contMDiffOn_invFun:=contMDiffOn_id }
    refine ⟨Q,h,?_⟩
    intro z hz
    have out : ¬ ∃ i, z ∈ patch p L a s i := fun e => hz (mem_iUnion.mpr e)
    simp [modify,out,Q,E,OpenPartialHomeomorph.ofSet]

/-- The knot modification preserves the local diffeomorphism property of
the round normal coordinates along the entire zero section. -/
theorem germ_localDiffeomorph_of_framed (x : surface g)
    (round : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ (Tube.framed g p L).chart (x,0)) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ (germ p L a s T) (x,0) :=
  IsLocalDiffeomorphAt.comp (𝓡 4) X round (locally_modify p L a s T ⟨x,((Tube.framed g p L).zero x).symm⟩)

/-- Beyond the compact axial band of an original disk, the ambient
modification is the identity for every point of its block. -/
theorem germ_at_straight_end (i : Fin g) (x : surface g) (z : ℂ) (b : Block)
    (hb : (s i).d < b.2.1) (eqn : (Tube.framed g p L).chart (x,z) = B i b) :
    germ p L a s T (x,z) = (Tube.framed g p L).chart (x,z) := by
  classical
  have no : ¬ ∃ j, B i b ∈ patch p L a s j := by
    rintro ⟨j,hj⟩
    by_cases e : j=i
    · subst j
      obtain ⟨w,hw,ew⟩ := hj
      have eb := (B i).toPartialEquiv.injOn (block_full i p L ▸ mem_univ w)
        (block_full i p L ▸ mem_univ b) ew
      exact hb.not_ge (eb ▸ hw.2.1.2)
    · exact Set.disjoint_left.mp (disjoint_targets j p L e) (patch_in p L a s j hj)
        ((B i).map_source (block_full i p L ▸ mem_univ b))
  simp [germ,eqn,modify,no]

end EmbeddedSurfaces.Geometry.Seed.NormalGerm
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.germ_zero
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.germ_local

#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.productTube

#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.smooth_germ_neighborhood
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.germ_localDiffeomorph_of_framed

#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.germ_at_straight_end
