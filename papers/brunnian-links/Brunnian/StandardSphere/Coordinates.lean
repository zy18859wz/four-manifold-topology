module

public import Brunnian.Appendix.Geometry
public import Brunnian.Geometry.Isotopy

/-!
# The round sphere and the coordinate sphere

Pad a Euclidean vector with zero coordinates and project back to the
first coordinates. In dimensions fitting in the ten ambient coordinates
these maps identify Mathlib's round sphere with the coordinate model.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology

variable {d n m : ℕ}

/-- Extend the vector by zero on the unused coordinate axes. -/
def pad (d : ℕ) : E d →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j => if h : j.val < d then x ⟨j.val,h⟩ else 0
    map_add' := by
      intro x y
      funext j
      by_cases h : j.val < d
      · simp [h]
      · simp [h]
    map_smul' := by
      intro r x
      funext j
      by_cases h : j.val < d
      · simp [h]
      · simp [h] }

/-- Keep the first d coordinates, equipped with the Euclidean norm. -/
def trim (hd : d ≤ 10) : V →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j : Fin d => x (Fin.castLE hd j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem pad_apply (x : E d) (j : Fin 10) :
    pad d x j = if h : j.val < d then x ⟨j.val,h⟩ else 0 := rfl

theorem trim_apply (hd : d ≤ 10) (x : V) (j : Fin d) :
    trim hd x j = x (Fin.castLE hd j) := rfl

@[simp] theorem trim_pad (hd : d ≤ 10) (x : E d) : trim hd (pad d x) = x := by
  ext j
  simp [trim_apply,pad_apply,j.isLt]

theorem pad_trim (hd : d ≤ 10) {x : V} (hx : x ∈ plane d) : pad d (trim hd x) = x := by
  funext j
  rw [pad_apply]
  split
  · rfl
  · exact (hx _ (by omega)).symm

theorem pad_plane (x : E d) : pad d x ∈ plane d := by
  intro j hj
  rw [pad_apply,dite_eq_right (not_lt.mpr hj)]

theorem norm_sq_trim (hd : d ≤ 10) (x : V) :
    ‖trim hd x‖ ^ 2 = squareSum 0 d x := by
  rw [EuclideanSpace.norm_sq_eq,squareSum]
  refine Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd) _ _ ?_ ?_
  · intro i hi
    exact ite_eq_right (fun h => hi ⟨⟨i.val,h.2⟩,rfl⟩)
  · intro j
    rw [trim_apply,Real.norm_eq_abs,sq_abs,ite_eq_left ⟨Nat.zero_le _,j.isLt⟩]

theorem pad_embedding (hd : d ≤ 10) : IsEmbedding (pad d) :=
  IsEmbedding.of_leftInverse (trim_pad hd) (trim hd).continuous (pad d).continuous

def point (x : S n) : V := pad (n + 1) x.val

@[simp] theorem trim_point (hn : n < 10) (x : S n) : trim hn (point x) = x.val :=
  trim_pad hn x.val

theorem point_embedding (hn : n < 10) : IsEmbedding (@point n) :=
  (pad_embedding hn).comp IsEmbedding.subtypeVal

theorem point_inj (hn : n < 10) : Injective (@point n) := (point_embedding hn).injective

theorem point_mem (hn : n < 10) (x : S n) : point x ∈ sphere n := by
  refine ⟨pad_plane _,?_⟩
  rw [← norm_sq_trim hn,trim_point]
  simp

theorem trim_mem (hn : n < 10) {x : V} (hx : x ∈ sphere n) :
    trim hn x ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere,dist_zero_right]
  have eq := (norm_sq_trim hn x).trans hx.2
  nlinarith [norm_nonneg (trim hn x)]

theorem full (hn : n < 10) : range (@point n) = sphere n := by
  refine (range_eq_iff _ _).mpr ⟨point_mem hn,fun x hx => ?_⟩
  exact ⟨⟨trim hn x,trim_mem hn hx⟩,pad_trim hn hx.1⟩

/-- The identification uses the specified coordinates in both directions. -/
def homeo (hn : n < 10) : S n ≃ₜ sphere n where
  toFun x := ⟨point x,point_mem hn x⟩
  invFun x := ⟨trim hn x.val,trim_mem hn x.property⟩
  left_inv x := Subtype.ext (trim_point hn x)
  right_inv x := Subtype.ext (pad_trim hn x.property.1)
  continuous_toFun := (point_embedding hn).continuous.subtype_mk _
  continuous_invFun := ((trim hn).continuous.comp continuous_subtype_val).subtype_mk _

theorem image_subset (hn : n < 10) (U : Set (S n)) : point '' U ⊆ sphere n :=
  fun _ h => (full hn).le (image_subset_range _ _ h)

theorem image_preimage (hn : n < 10) {X : Region} (hx : X ⊆ sphere n) :
    point '' (@point n ⁻¹' X) = X := by
  rw [image_preimage_eq_inter_range,full hn,inter_eq_left.mpr hx]

/-- An arbitrary ambient representative of a map between round spheres. -/
def express (f : S n → S m) : V → V := extend point (point ∘ f) id

theorem express_apply (hn : n < 10) (f : S n → S m) (x : S n) :
    express f (point x) = point (f x) :=
  (point_inj hn).extend_apply _ _ _

theorem recover_map (hn : n < 10) (hm : m < 10) {a : V → V}
    (h : MapsTo a (sphere n) (sphere m)) :
    ∃ f : S n → S m, ∀ x, a (point x) = point (f x) := by
  have ex (x : S n) : ∃ y : S m, point y = a (point x) :=
    (full hm).ge (h (point_mem hn x))
  choose f hf using ex
  exact ⟨f,fun x => (hf x).symm⟩

variable {f : S n → S m} {a : V → V}

theorem image_eq (h : ∀ x, a (point x) = point (f x)) (U : Set (S n)) :
    a '' (point '' U) = point '' (f '' U) := by
  rw [← image_comp,← image_comp,show a ∘ point = point ∘ f from funext h]

theorem range_eq (hn : n < 10) (h : ∀ x, a (point x) = point (f x)) :
    a '' sphere n = point '' range f := by
  have e := image_eq h univ
  rwa [image_univ,image_univ,full hn] at e

theorem maps (hn : n < 10) (hm : m < 10) (h : ∀ x, a (point x) = point (f x)) :
    MapsTo a (sphere n) (sphere m) :=
  mapsTo_iff_image_subset.mpr ((range_eq hn h).le.trans (image_subset hm _))

end Brunnian.StandardSphere
