module

public import Brunnian.Euclidean.OpenSphere
public import Brunnian.Units.Stereo
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Tactic.FinCases

/-!
# Mathlib's cylinder and its five-coordinate realization

The first two coordinates are the given unit vector in the Euclidean
plane. Only this pair is normalized in the retraction. No point at
infinity is added in the three remaining Euclidean coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Set Function Topology Appendix StandardSphere KnotUnits.Stereo
open scoped Manifold ContDiff

abbrev Cylinder := S 1 × E 3
abbrev cylinderModel := (𝓡 1).prod 𝓘(ℝ,E 3)

namespace Cylinder

def tail : V →L[ℝ] E 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j : Fin 3 => x ⟨j.val+2,by omega⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def join : E 2 × E 3 →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => pt (x.1 0) (x.1 1) (x.2 0) (x.2 1) (x.2 2)
    map_add' := by
      intro a b
      funext i
      fin_cases i <;> simp [pt]
    map_smul' := by
      intro r a
      funext i
      fin_cases i <;> simp [pt] }

theorem trim_join (x : E 2 × E 3) : trim (by decide : 2 ≤ 10) (join x) = x.1 := by
  ext i
  fin_cases i <;> rfl

theorem tail_join (x : E 2 × E 3) : tail (join x) = x.2 := by
  ext i
  fin_cases i <;> rfl

theorem join_emb : IsEmbedding join :=
  IsEmbedding.of_leftInverse (f := fun z => (trim (by decide : 2 ≤ 10) z,tail z))
    (fun x => Prod.ext (trim_join x) (tail_join x))
    ((trim (by decide : 2 ≤ 10)).continuous.prodMk tail.continuous) join.continuous

def c (x : Cylinder) := join (x.1.val,x.2)
theorem emb : IsEmbedding c :=
  join_emb.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)

theorem smooth : ContMDiff cylinderModel 𝓘(ℝ,V) ∞ c := by
  have h : ContMDiff cylinderModel 𝓘(ℝ,E 2) ∞ (fun x : Cylinder => x.1.val) := by
    let _ : Fact (Module.finrank ℝ (E 2) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_coe_sphere.comp contMDiff_fst
  exact join.contDiff.contMDiff.comp (h.prodMk_space contMDiff_snd)

theorem image : range c = cylinder := by
  ext x
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨pt_plane _ _ _ _ _,?_⟩
    rw [← norm_sq_trim (by decide : 2 ≤ 10),c,trim_join]
    simp
  · intro h
    let u := trim (by decide : 2 ≤ 10) x
    have hu : u ∈ Metric.sphere (0 : E 2) 1 := by
      have q : ‖u‖^2 = 1 := (norm_sq_trim _ x).trans h.2
      rw [Metric.mem_sphere,dist_zero_right]
      nlinarith [norm_nonneg u]
    exact ⟨(⟨u,hu⟩,tail x),unpack h.1⟩

theorem radial_mem (x : Cylinder) : c x ∈ radialDomain (by decide : 1 < 10) := by
  change trim (by decide : 2 ≤ 10) (join _) ≠ 0
  rw [trim_join]
  exact ne_zero_of_mem_unit_sphere x.1

theorem radial_c (x : Cylinder) (b : S 1) :
    radial (by decide : 1 < 10) b (c x) = x.1 := by
  apply Subtype.ext
  rw [radial,dite_eq_left (show trim (by decide : 2 ≤ 10) (c x) ≠ 0 from radial_mem x)]
  change NormedSpace.normalize (trim (by decide : 2 ≤ 10) (c x)) = _
  rw [c,trim_join,NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)]

def realization : Realization cylinderModel Cylinder cylinder where
  c := c
  emb := emb
  image := image
  smooth := smooth
  retract x :=
    ⟨_,radial_open (by decide : 1 < 10),radial_mem x,
     fun z => (radial (by decide : 1 < 10) x.1 z,tail z),
     (radial_smooth _ _).prodMk tail.contDiff.contMDiff.contMDiffOn,
     fun y _ => Prod.ext (radial_c y x.1) (tail_join (y.1.val,y.2))⟩

end Cylinder
end Brunnian.Euclidean
