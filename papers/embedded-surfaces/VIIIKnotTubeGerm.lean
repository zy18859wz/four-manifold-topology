import VIIIFatLongKnot

/-! A relative tubular chart may have a nonconstant radius along its
compact middle. Extract a uniform cylinder and calculate its rescaling. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.FatLong
open Rim

/-- Tubular coordinates on an unspecified neighborhood of the zero
section. The coordinates extend the given identity germ on the ends. -/
structure RelativeGerm (a : ℝ → Slice) where
  chart : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞
  zero_mem : ∀ u,(u,0)∈chart.source
  axis_eq : ∀ u, chart (u,0)=a u
  ends : ∃ R : ℝ, 1≤R ∧ ∃ e : ℝ, 0<e ∧
    ∀ u, R≤|u| → ∀ z:ℂ, ‖z‖<e → (u,z)∈chart.source ∧ chart (u,z)=(u,z)

variable {a : ℝ→Slice} (T : RelativeGerm a)

theorem uniform_radius : ∃ R : ℝ, 1≤R ∧ ∃ e : ℝ,0<e ∧
    (∀ u z, ‖z‖<e → (u,z)∈T.chart.source) ∧
    ∀ u,R≤|u| → ∀ z, ‖z‖<e → T.chart (u,z)=(u,z) := by
  obtain ⟨R,hR,e,he,away⟩:=T.ends
  have mid : Icc (-R) R ×ˢ {0} ⊆ T.chart.source := by
    rintro ⟨u,z⟩ ⟨_,hz⟩
    rw [mem_singleton_iff] at hz
    change z=0 at hz
    subst z
    exact T.zero_mem u
  obtain ⟨U,V,_,vOpen,allU,allV,strip⟩:=generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x:=(0:ℂ))) T.chart.open_source mid
  obtain ⟨d,hd,bd⟩:=Metric.isOpen_iff.mp vOpen 0 (allV (mem_singleton _))
  refine ⟨R,hR,min d e,lt_min hd he,?_,?_⟩
  · intro u z hz
    by_cases h : R≤|u|
    · exact (away u h z (lt_of_lt_of_le hz (min_le_right _ _))).1
    · exact strip ⟨allU (abs_le.mp (le_of_not_ge h)),bd (by simpa [Metric.mem_ball] using lt_of_lt_of_le hz (min_le_left _ _))⟩
  · exact fun u hu z hz=>(away u hu z (lt_of_lt_of_le hz (min_le_right _ _))).2

def dilation (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (r : ℝ) (hr : 0<r) : V ≃L[ℝ] V where
  toFun z := r • z
  invFun z := r⁻¹ • z
  map_add' := smul_add r
  map_smul' t z := smul_comm _ _ _
  left_inv _ := by simp [hr.ne']
  right_inv _ := by simp [hr.ne']
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private def normalDomain : Set Slice := univ ×ˢ Metric.ball (0:ℂ) 2
private def domainId : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞ where
  __ := OpenPartialHomeomorph.ofSet normalDomain (isOpen_univ.prod Metric.isOpen_ball)
  contMDiffOn_toFun := contMDiffOn_id
  contMDiffOn_invFun := contMDiffOn_id

private def smoothLinear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (d : V≃L[ℝ]V) :
    V ≃ₘ⟮𝓘(ℝ,V),𝓘(ℝ,V)⟯ V where
  toEquiv := d.toEquiv
  contMDiff_toFun := d.contDiff.contMDiff
  contMDiff_invFun := d.symm.contDiff.contMDiff

include T in
/-- Simultaneously change the two stereographic axes. Positive real
dilations keep the order on the knot parameter. -/
theorem cylinder : ∃ (B : Cylinder) (L : ℝ≃L[ℝ]ℝ) (J : Slice≃L[ℝ]Slice),
    StrictMono L ∧ ∀ t, B.chart (t,0) = J (a (L.symm t)) := by
  obtain ⟨R,hR,e,he,strip,away⟩:=uniform_radius T
  let d := e/3
  have hd : 0<d := by dsimp [d]; positivity
  have Rp : 0<R := lt_of_lt_of_le zero_lt_one hR
  let X := dilation ℝ R Rp
  let N := dilation ℂ d hd
  let A := X.prodCongr N
  let v := (smoothLinear A).toPartialDiffeomorph
  let f := ((domainId.trans v).trans T.chart).trans v.symm
  have disk {z : ℂ} (hz : ‖z‖<2) : ‖d • z‖ < e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    dsimp [d] at *
    nlinarith [mul_lt_mul_of_pos_left hz he]
  have dom : f.source=normalDomain := by
    ext x
    change (((x ∈ normalDomain ∧ _∈univ) ∧ A x ∈ T.chart.source) ∧ _∈univ) ↔ x∈normalDomain
    simp only [mem_univ,and_true,and_iff_left_iff_imp]
    exact fun hx=>strip _ _ (disk (by simpa [normalDomain,Metric.mem_ball] using hx.2))
  let B : Cylinder := { chart := f, domain := dom, support := by
                          intro u hu z hz
                          change A.symm (T.chart (R*u,d • z)) = (u,z)
                          have large : R≤|R*u| := by rw [abs_mul,abs_of_pos Rp]; nlinarith
                          rw [away _ large _ (disk hz)]
                          exact A.symm_apply_apply (u,z) }
  refine ⟨B,X.symm,A.symm,?_,?_⟩
  · exact fun _ _ h => mul_lt_mul_of_pos_left h (inv_pos.mpr Rp)
  · intro t
    change A.symm (T.chart (R*t,d • (0:ℂ)))=A.symm (a (R*t))
    rw [smul_zero,T.axis_eq]

end EmbeddedSurfaces.Geometry.KnotChoice.FatLong
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.FatLong.uniform_radius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.FatLong.cylinder
