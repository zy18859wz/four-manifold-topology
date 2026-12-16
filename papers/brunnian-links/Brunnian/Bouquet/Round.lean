module

public import Brunnian.Bouquet.Model
public import Brunnian.StandardSphere.Immersion
public import Brunnian.StandardSphere.Smooth
public import Brunnian.Appendix.Complement

/-!
# Parallel round disks and the complement of an unlink

A stereographic chart sends the disks to parallel closed unit balls
over the even points on the horizontal axis. The chart extends over
the missing point by one-point compactification. The finite disk
theorem identifies the complement with that of any smooth unlink.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

variable {n m d : ℕ}

def pole (d : ℕ) : S d :=
  ⟨EuclideanSpace.single 0 1,by simp⟩

def planeChart (d : ℕ) : OpenPartialHomeomorph (S d) (E d) := chartAt (E d) (-pole d)

@[simp] theorem planeChart_source (d : ℕ) : (planeChart d).source = {pole d}ᶜ := by
  let _ : Fact (Module.finrank ℝ (E (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' d (- -pole d)).source = _
  rw [stereographic'_source,neg_neg]

@[simp] theorem planeChart_target (d : ℕ) : (planeChart d).target = univ := by
  let _ : Fact (Module.finrank ℝ (E (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (- -pole d)

theorem planeChart_embedding (d : ℕ) : IsOpenEmbedding (planeChart d).symm :=
  (planeChart d).symm.isOpenEmbedding (planeChart_target d)

theorem planeChart_range (d : ℕ) : range (planeChart d).symm = {pole d}ᶜ := by
  have h := (planeChart d).symm.image_source_eq_target
  rwa [OpenPartialHomeomorph.symm_source,planeChart_target,image_univ,
    OpenPartialHomeomorph.symm_target,planeChart_source] at h

/-- Stereographic compactification of every positive-dimensional
Euclidean space. The added point maps to the chosen pole. -/
def onePointSphere (n : ℕ) : OnePoint (E (n+1)) ≃ₜ S (n+1) :=
  OnePoint.equivOfIsEmbeddingOfRangeEq (pole (n+1)) (planeChart (n+1)).symm
    (planeChart_embedding _).isEmbedding (planeChart_range _)

@[simp] theorem onePointSphere_infty (n : ℕ) :
    onePointSphere n OnePoint.infty = pole (n+1) := rfl

@[simp] theorem onePointSphere_coe (x : E (n+1)) :
    onePointSphere n x = (planeChart (n+1)).symm x := rfl

def onePointLine : OnePoint ℝ ≃ₜ S 1 :=
  let k : ℝ ≃L[ℝ] E 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  k.toHomeomorph.onePointCongr.trans (onePointSphere 0)

@[simp] theorem onePointLine_infty : onePointLine OnePoint.infty = pole 1 := rfl

def flat (n : ℕ) : Space n ≃L[ℝ] E (n+2) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    omega)

def onePointSpace (n : ℕ) : OnePoint (Space n) ≃ₜ S (n+2) :=
  (flat n).toHomeomorph.onePointCongr.trans (onePointSphere (n+1))

@[simp] theorem onePointSpace_infty (n : ℕ) :
    onePointSpace n OnePoint.infty = pole (n+2) := rfl

def affine (n : ℕ) : Space n → S (n+2) := (planeChart (n+2)).symm ∘ flat n

def coords (n : ℕ) : S (n+2) → Space n := (flat n).symm ∘ planeChart (n+2)

@[simp] theorem onePointSpace_coe (x : Space n) : onePointSpace n x = affine n x := rfl

@[simp] theorem coords_affine (x : Space n) : coords n (affine n x) = x := by
  have h : flat n x ∈ (planeChart (n+2)).target := by simp
  rw [coords,affine,comp_apply,comp_apply,(planeChart _).right_inv h,
    ContinuousLinearEquiv.symm_apply_apply]

theorem affine_smooth (n : ℕ) : ContMDiff 𝓘(ℝ,Space n) (𝓡 (n+2)) ∞ (affine n) := by
  have h : ContMDiffOn (𝓡 (n+2)) (𝓡 (n+2)) ∞ (planeChart (n+2)).symm
      (planeChart (n+2)).target := contMDiffOn_chart_symm
  rw [planeChart_target,contMDiffOn_univ] at h
  exact h.comp (flat n).contDiff.contMDiff

theorem coords_smooth (x : Space n) :
    ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,Space n) ∞ (coords n) (affine n x) := by
  have h : ContMDiffOn (𝓡 (n+2)) (𝓡 (n+2)) ∞ (planeChart (n+2))
      (planeChart (n+2)).source := contMDiffOn_chart
  have hx : affine n x ∈ (planeChart (n+2)).source :=
    (planeChart _).map_target (by simp)
  exact ((flat n).symm.contDiff.contMDiff _).comp _
    (h.contMDiffAt ((planeChart _).open_source.mem_nhds hx))

/-- The whole affine hyperplane, restricted later to the closed ball. -/
def roundDisk (n : ℕ) (i : Fin m) (u : E (n+1)) : S (n+2) := affine n (center i,u)

def project (n : ℕ) : S (n+2) → E (n+1) := Prod.snd ∘ coords n

@[simp] theorem project_disk (i : Fin m) (u : E (n+1)) : project n (roundDisk n i u) = u := by
  rw [project,comp_apply,roundDisk,coords_affine]

theorem project_smooth (x : Space n) :
    ContMDiffAt (𝓡 (n+2)) (𝓡 (n+1)) ∞ (project n) (affine n x) :=
  (contDiff_snd.contMDiff _).comp _ (coords_smooth x)

theorem roundDisk_embedded (n : ℕ) (i : Fin m) :
    IsSmoothEmbedding (𝓡 (n+1)) (𝓡 (n+2)) ∞ (roundDisk n i) := by
  let j (u : E (n+1)) : Space n := (center i,u)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have em : IsEmbedding j :=
    IsEmbedding.of_comp hj.continuous continuous_snd IsEmbedding.id
  have ea : IsEmbedding (affine n) := (planeChart_embedding _).isEmbedding.comp
    (flat n).toHomeomorph.isEmbedding
  refine ⟨StandardSphere.Normal.immersion ((affine_smooth n).comp hj.contMDiff) ?_,ea.comp em⟩
  exact fun x => ⟨project n,project_smooth (j x),Eventually.of_forall fun z => project_disk i z⟩

/-- Radial projection is only needed near the unit sphere. -/
def toSphere (n : ℕ) (u : E (n+1)) : S n :=
  if h : u ≠ 0 then
    ⟨NormedSpace.normalize u,mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩
  else pole n

@[simp] theorem toSphere_val (u : S n) : toSphere n u.val = u := by
  apply Subtype.ext
  rw [toSphere,dite_eq_left (ne_zero_of_mem_unit_sphere u)]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)

theorem toSphere_smooth (u : S n) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ (toSphere n) u.val := by
  let U := {x : E (n+1) | x ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hs : ContMDiffOn (𝓡 (n+1)) (𝓡 n) ∞ (toSphere n) U := by
    apply StandardSphere.into_sphere_on ho
    have h : ContDiffOn ℝ ∞ id U := contDiffOn_id
    have k := ((ContDiffOn.norm ℝ h (fun _ hx => hx)).inv
      (fun _ hx => norm_ne_zero_iff.mpr hx)).smul h
    refine k.contMDiffOn.congr ?_
    intro x hx
    rw [comp_apply,toSphere,dite_eq_left (show x ≠ 0 from hx)]
    rfl
  exact hs.contMDiffAt (ho.mem_nhds (ne_zero_of_mem_unit_sphere u))

theorem roundSphere_embedded (n : ℕ) (i : Fin m) :
    IsSmoothEmbedding (𝓡 n) (𝓡 (n+2)) ∞ (roundDisk n i ∘ Subtype.val : S n → S (n+2)) := by
  let _ : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have hd := roundDisk_embedded n i
  refine ⟨StandardSphere.Normal.immersion (hd.contMDiff.comp contMDiff_coe_sphere) ?_,
    hd.isEmbedding.comp IsEmbedding.subtypeVal⟩
  intro u
  refine ⟨toSphere n ∘ project n,?_,Eventually.of_forall (fun z => ?_)⟩
  · apply ContMDiffAt.comp _ _ (project_smooth (center i,u.val))
    change ContMDiffAt _ _ _ _ (project n (roundDisk n i u.val))
    rw [project_disk]
    exact toSphere_smooth u
  · exact (congrArg (toSphere n) (project_disk i z.val)).trans (toSphere_val z)

theorem disk_disjoint {i j : Fin m} (hne : i ≠ j) (s t : Set (E (n+1))) :
    Disjoint (roundDisk n i '' s) (roundDisk n j '' t) := by
  rw [disjoint_left]
  rintro _ ⟨u,_,rfl⟩ ⟨v,_,h⟩
  have e : (center i,u) = (center j,v) := (coords_affine _).symm.trans
    ((congrArg (coords n) h.symm).trans (coords_affine _))
  exact hne (center_inj (congrArg Prod.fst e))

theorem sphere_range (n : ℕ) (i : Fin m) :
    range (roundDisk n i ∘ Subtype.val : S n → S (n+2)) =
      roundDisk n i '' Metric.sphere 0 1 := by
  ext x
  exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩,
    fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩⟩

def roundLink (n m : ℕ) : Link n m where
  param i := roundDisk n i ∘ Subtype.val
  embedded := roundSphere_embedded n
  disjoint := by
    intro i j h
    rw [sphere_range,sphere_range]
    exact disk_disjoint h _ _

theorem roundLink_component (n : ℕ) (i : Fin m) :
    (roundLink n m).component i = roundDisk n i '' Metric.sphere 0 1 := sphere_range n i

theorem roundLink_unlink (n m : ℕ) : (roundLink n m).IsUnlink :=
  ⟨roundDisk n,roundDisk_embedded n,fun _ _ h => disk_disjoint h _ _,
    fun i => (roundLink_component n i).symm⟩

theorem outside_iff (z : OnePoint (Space n)) :
    z ∈ outside n m ↔ onePointSpace n z ∈ (roundLink n m).supportᶜ := by
  apply not_congr
  constructor
  · intro h
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,(roundLink_component n i).ge ⟨u,hu,rfl⟩⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨u,hu,he⟩ := (roundLink_component n i).le hi
    exact mem_iUnion.mpr ⟨i,u,hu,(onePointSpace n).injective he⟩

/-- The complement of the parallel spheres in the one-point compactification. -/
def outside_equiv (n m : ℕ) : ↥(outside n m) ≃ₜ (roundLink n m).Complement :=
  (onePointSpace n).subtype fun z => outside_iff z

variable {L U : Link n m}

theorem unlink_outside (disks : FiniteDiskTheorem) (hU : U.IsUnlink) :
    Nonempty (U.Complement ≃ₜ ↥(outside n m)) := by
  obtain ⟨H,h⟩ := Link.isotopy_of_unlinks disks hU (roundLink_unlink n m)
  exact ⟨(Link.complementHomeomorph (H.atTime 1).toHomeomorph h).trans
    (outside_equiv n m).symm⟩

/-- Only a homeomorphism of pairs with any smooth unlink is needed. -/
theorem outside_of_pair (disks : FiniteDiskTheorem) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    Nonempty (L.Complement ≃ₜ ↥(outside n m)) := by
  obtain ⟨g⟩ := unlink_outside disks hU
  exact ⟨(Link.complementHomeomorph e he).trans g⟩

/-- The comparison includes the empty link and two-spheres. -/
theorem outside_homeo (disks : FiniteDiskTheorem) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) :
    Nonempty (L.Complement ≃ₜ ↥(outside n m)) := by
  obtain ⟨H,h⟩ := ht
  exact outside_of_pair disks hU (H.atTime 1) h

end Brunnian.Bouquet
