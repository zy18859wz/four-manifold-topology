import EmbeddedSurfaces.Geometry.SeedDiskChart
import EmbeddedSurfaces.Geometry.SeedDiskSurgery

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskChart
variable {g : ℕ} (i : Fin g)

def polarRow (q : Circle × Plane) : Space :=
  (q.2.1, (1+q.2.2)*(q.1:ℂ).re, (1+q.2.2)*(q.1:ℂ).im)
private theorem polarRow_cont : Continuous polarRow := by unfold polarRow; fun_prop
private theorem unit_sq (z : Circle) : (z:ℂ).re^2 + (z:ℂ).im^2 = 1 := by
  simpa [Complex.normSq_apply,pow_two] using Circle.normSq_coe z

/-- One product width works for every angle on the rim of this disk. -/
theorem exists_band : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ z : Circle, ∀ t u : ℝ,
    t ∈ Metric.ball 0 d → u ∈ Metric.ball 0 d → polarRow (z,t,u) ∈ (chart i).source := by
  let W := polarRow ⁻¹' (chart i).source
  have hopen : IsOpen W := (chart i).open_source.preimage polarRow_cont
  have core : (univ : Set Circle) ×ˢ ({0} : Set Plane) ⊆ W := by
    rintro ⟨z,q⟩ ⟨_,hq⟩
    have eqn : q = (0:Plane) := hq
    subst q
    have h := includes_disk i ⟨((z:ℂ).re,(z:ℂ).im),(unit_sq z).le⟩
    change polarRow (z,(0:Plane)) ∈ src i; simpa only [polarRow, Prod.fst_zero, Prod.snd_zero, add_zero, one_mul] using h
  obtain ⟨A,B,_,op,Aall,Bzero,ok⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hopen core
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op 0 (Bzero (mem_singleton _))
  let d := min r (1/2:ℝ)
  refine ⟨d,lt_min hr (by norm_num),lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  intro z t u ht hu
  apply ok (show (z,(t,u)) ∈ A ×ˢ B from ⟨Aall (mem_univ z),sub ?_⟩)
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨lt_of_lt_of_le ht (min_le_left ..),lt_of_lt_of_le hu (min_le_left ..)⟩

def band := (exists_band i).choose
theorem band_pos : 0 < band i := (exists_band i).choose_spec.1
theorem band_lt : band i < 1 := (exists_band i).choose_spec.2.1
theorem band_mem (z : Circle) (t u : ℝ) (ht : t ∈ Metric.ball 0 (band i)) (hu : u ∈ Metric.ball 0 (band i)) :
    polarRow (z,t,u) ∈ (chart i).source := (exists_band i).choose_spec.2.2 z t u ht hu

def chartHeight : PartialDiffeomorph 𝓘(ℝ,Puncture.Four) 𝓘(ℝ,Puncture.Four) Puncture.Four Puncture.Four ∞ where
  __ := (chart i).toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ)
  contMDiffOn_toFun := ((chart i).contMDiffOn_toFun.contDiffOn.prodMap (contDiffOn_id (s := univ) (n := ∞) (𝕜 := ℝ))).contMDiffOn
  contMDiffOn_invFun := ((chart i).contMDiffOn_invFun.contDiffOn.prodMap (contDiffOn_id (s := univ) (n := ∞) (𝕜 := ℝ))).contMDiffOn

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

def roundChart : PartialDiffeomorph 𝓘(ℝ,Puncture.Four) (𝓡 4) Puncture.Four (StandardSphere 4) ∞ where
  __ := (Rim.puncture p L).symm
  contMDiffOn_toFun := by
    letI : Fact (Module.finrank ℝ (Euclid 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let e := stereographic' 4 p
    have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
      IsManifold.subset_maximalAtlas (show e ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
    exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right
  contMDiffOn_invFun := by
    letI : Fact (Module.finrank ℝ (Euclid 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let e := stereographic' 4 p
    have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
      IsManifold.subset_maximalAtlas (show e ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
    exact L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)

theorem finite_range (a : Puncture.Four) :
    roundChart p L a ∈ range (roundMap p L g) ↔ a.1 ∈ surface g ∧ a.2 = 0 := by
  constructor
  · rintro ⟨s,eqn⟩
    have h : (s.val,(0:ℝ)) = a := (Rim.puncture p L).symm.injOn (by simp) (by simp) eqn
    rw [← h]; exact ⟨s.property,rfl⟩
  · rintro ⟨hs,hh⟩
    exact ⟨⟨a.1,hs⟩,congrArg (Rim.puncture p L).symm (Prod.ext rfl hh.symm)⟩
end EmbeddedSurfaces.Geometry.Seed.DiskChart
