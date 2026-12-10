import VIIISimplexGeometry
import TauCeti.AlgebraicTopology.Singular.Reduced

/-! Radial projection from the Euclidean puncture to the ordered simplex boundary.
The maximum of the outward affine-coordinate deficits is the radial gauge up to
the common barycentric weight. -/
noncomputable section
open CategoryTheory Convexity Topology
set_option backward.isDefEq.respectTransparency false
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization
open EmbeddedSurfaces.Geometry.LocalOrientation
namespace IndependentOrientation.Radial

abbrev Boundary (n : ℕ) := {s : Simplex n // ∃ i, s.weights i = 0}
abbrev Punctured (n : ℕ) := {x : Fin n → ℝ // x ≠ 0}

private def b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

/-- The linear deficits from the barycenter in the inverse barycentric coordinates. -/
def deficit {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (∑ i, x i) (fun i => -x i)

private theorem deficit_cont {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun x : Fin n → ℝ => deficit x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun x : Fin n → ℝ => ∑ i, x i)
    fun_prop
  · change Continuous (fun x : Fin n → ℝ => -x j)
    fun_prop

private theorem sum_deficit {n : ℕ} (x : Fin n → ℝ) : ∑ i, deficit x i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [deficit]

/-- Its level at the barycentric weight is exactly the simplex boundary. -/
def height {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (deficit x)

theorem continuous_height (n : ℕ) : Continuous (@height n) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => deficit_cont i)

private theorem le_height {n} (x : Fin n → ℝ) (i) : deficit x i ≤ height x :=
  Finset.le_sup' _ (Finset.mem_univ i)

private theorem attains_height {n} (x : Fin n → ℝ) : ∃ i, height x = deficit x i := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (deficit x)
  exact ⟨i, hi⟩

theorem height_pos {n} (x : Punctured n) : 0 < height x.val := by
  by_contra! h
  have nonneg (i : Fin n) : 0 ≤ x.val i := by
    have := (le_height x.val i.succ).trans h
    change -x.val i ≤ 0 at this
    linarith
  have hsum : ∑ i, x.val i ≤ 0 := (le_height x.val 0).trans h
  apply x.property
  funext i
  exact le_antisymm ((Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)).trans hsum)
    (nonneg i)

private theorem sum_b (n : ℕ) : (∑ _ : Fin (n+1), b n) = 1 := by
  simp [b, Nat.cast_add_one, show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem coordinate_weight {n} (s : Simplex n) (i : Fin (n+1)) :
    s.weights i = b n - deficit (coordinate n s) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := s.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    have hb := sum_b n
    rw [Fin.sum_univ_succ] at hb
    change s.weights 0 = b n - ∑ i : Fin n, (s.weights i.succ - b n)
    rw [Finset.sum_sub_distrib]
    linarith
  · change s.weights j.succ = b n - -(s.weights j.succ - b n)
    ring

theorem height_coordinate_le {n} (s : Simplex n) : height (coordinate n s) ≤ b n := by
  obtain ⟨i, hi⟩ := attains_height (coordinate n s)
  rw [hi]
  have hh : 0 ≤ s.weights i := s.nonneg i
  rw [coordinate_weight] at hh
  exact sub_nonneg.mp hh

theorem height_boundary {n} (s : Boundary n) : height (coordinate n s.val) = b n := by
  obtain ⟨i, hi⟩ := s.property
  exact le_antisymm (height_coordinate_le s.val) (by
    linarith [coordinate_weight s.val i, le_height (coordinate n s.val) i])

/-- The given ordered affine coordinates restricted to the geometric boundary. -/
def inclusion (n : ℕ) : C(Boundary n, Punctured n) where
  toFun s := ⟨coordinate n s.val, by
    intro h
    have hc : s.val = center n := (coordinate_embedding n).injective (h.trans (coordinate_center n).symm)
    obtain ⟨i, hi⟩ := s.property
    rw [hc] at hi
    simp [center, StdSimplex.weights_barycenter_apply] at hi
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  continuous_toFun := ((coordinate n).continuous.comp continuous_subtype_val).subtype_mk _

private def scale {n} (x : Punctured n) : ℝ := b n / height x.val
private theorem scale_pos {n} (x : Punctured n) : 0 < scale x :=
  div_pos (b_pos n) (height_pos x)
private theorem continuous_scale (n) : Continuous (@scale n) :=
  continuous_const.div ((continuous_height n).comp continuous_subtype_val)
    (fun x => (height_pos x).ne')

private def radialWeights {n} (x : Punctured n) (i : Fin (n+1)) :=
  b n - scale x * deficit x.val i

private theorem scale_mul_height {n} (x : Punctured n) : scale x * height x.val = b n :=
  div_mul_cancel₀ _ (height_pos x).ne'

private def radialPoint {n} (x : Punctured n) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm (radialWeights x)
  nonneg i := by
    change 0 ≤ b n - scale x * deficit x.val i
    linarith [mul_le_mul_of_nonneg_left (le_height x.val i) (scale_pos x).le, scale_mul_height x]
  total := by
    rw [Finsupp.equivFunOnFinite_symm_sum]
    simp [radialWeights, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_deficit, b, show (n : ℝ) + 1 ≠ 0 by positivity]

/-- The inverse radial map divides each ray by its maximal deficit, thereby making
at least one barycentric weight zero. -/
def retract (n : ℕ) : C(Punctured n, Boundary n) where
  toFun x := ⟨radialPoint x, by
    obtain ⟨i, hi⟩ := attains_height x.val
    refine ⟨i, ?_⟩
    change b n - scale x * deficit x.val i = 0
    rw [← hi, scale_mul_height, sub_self]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff, continuous_pi_iff]
    intro i
    exact continuous_const.sub ((continuous_scale n).mul ((deficit_cont i).comp continuous_subtype_val))

theorem inclusion_retract_val {n} (x : Punctured n) :
    (inclusion n (retract n x)).val = scale x • x.val := by
  funext j
  change b n - scale x * -x.val j - b n = scale x * x.val j
  ring

private theorem scale_inclusion {n} (s : Boundary n) : scale (inclusion n s) = 1 := by
  change b n / height (coordinate n s.val) = 1
  rw [height_boundary, div_self (b_pos _).ne']

theorem retract_inclusion {n} (s : Boundary n) : retract n (inclusion n s) = s := by
  apply Subtype.ext
  apply (coordinate_embedding n).injective
  change (inclusion n (retract n (inclusion n s))).val = (inclusion n s).val
  rw [inclusion_retract_val, scale_inclusion, one_smul]


private def multiplier {n} (t : unitInterval) (x : Punctured n) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) * scale x

private theorem multiplier_pos {n} (t : unitInterval) (x : Punctured n) :
    0 < multiplier t x := by
  unfold multiplier
  rcases lt_or_eq_of_le t.property.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg t.property.1 (scale_pos x).le)
  · rw [h]
    simpa using scale_pos x

/-- A strong deformation of the Euclidean puncture onto the image of the boundary. -/
def homotopy (n : ℕ) : (ContinuousMap.id (Punctured n)).Homotopy
    ((inclusion n).comp (retract n)) where
  toFun tx := ⟨multiplier tx.1 tx.2 • tx.2.val,
    smul_ne_zero (multiplier_pos _ _).ne' tx.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hf : Continuous (fun tx : unitInterval × Punctured n => multiplier tx.1 tx.2) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul ((continuous_scale n).comp continuous_snd))
    exact hf.smul (continuous_subtype_val.comp continuous_snd)
  map_zero_left x := Subtype.ext (by simp [multiplier])
  map_one_left x := Subtype.ext (by
    change multiplier 1 x • x.val = (inclusion n (retract n x)).val
    simp [multiplier, inclusion_retract_val])

/-- Every point of the affine boundary stays fixed throughout the homotopy. -/
theorem homotopy_fixes {n} (t : unitInterval) (s : Boundary n) :
    homotopy n (t, inclusion n s) = inclusion n s := by
  apply Subtype.ext
  change multiplier t (inclusion n s) • _ = _
  simp [multiplier, scale_inclusion]

/-- The forward map of this equivalence is the chart restriction itself. -/
def equivalence (n : ℕ) : ContinuousMap.HomotopyEquiv (Boundary n) (Punctured n) where
  toFun := inclusion n
  invFun := retract n
  left_inv := by
    have h : (retract n).comp (inclusion n) = ContinuousMap.id _ := by
      ext x : 1
      exact retract_inclusion x
    rw [h]
  right_inv := ⟨(homotopy n).symm⟩

theorem isIso_inclusion (n m : ℕ) : IsIso
    ((TauCeti.reducedSingularHomologyFunctor R m).map (TopCat.ofHom (inclusion n))) :=
  ((equivalence n).reducedSingularHomologyIso R m).isIso_hom

abbrev PuncturedSimplex (n : ℕ) := {s : Simplex n // s ≠ center n}

/-- The actual affine coordinate map on the punctured simplex. -/
def puncturedCoordinate (n : ℕ) : C(PuncturedSimplex n, Punctured n) where
  toFun x := ⟨coordinate n x.val, fun h => x.property ((coordinate_embedding n).injective
    (h.trans (coordinate_center n).symm))⟩
  continuous_toFun := ((coordinate n).continuous.comp continuous_subtype_val).subtype_mk _

/-- The boundary is a subspace of the punctured simplex. -/
def simplexInclusion (n : ℕ) : C(Boundary n, PuncturedSimplex n) where
  toFun s := ⟨s.val, fun h => (inclusion n s).property (by
    change coordinate n s.val = 0
    rw [h, coordinate_center])⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private def interpolate {n} (t : unitInterval) (a d : Simplex n) : Simplex n where
  weights := (1 - (t : ℝ)) • a.weights + (t : ℝ) • d.weights
  nonneg i := by
    change 0 ≤ (1 - (t : ℝ)) * a.weights i + (t : ℝ) * d.weights i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (a.nonneg i))
      (mul_nonneg t.property.1 (d.nonneg i))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change ∑ i, ((1 - (t : ℝ)) * a.weights i + (t : ℝ) * d.weights i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      a.total_of_fintype, d.total_of_fintype]
    ring

private theorem coordinate_interpolate {n} (t : unitInterval) (x : PuncturedSimplex n) :
    coordinate n (interpolate t x.val (retract n (puncturedCoordinate n x)).val) =
      (homotopy n (t, puncturedCoordinate n x)).val := by
  have he := inclusion_retract_val (puncturedCoordinate n x)
  funext i
  have hi := congrFun he i
  change (retract n (puncturedCoordinate n x)).val.weights i.succ - b n =
    scale (puncturedCoordinate n x) * (x.val.weights i.succ - b n) at hi
  change (1 - (t : ℝ)) * x.val.weights i.succ + (t : ℝ) *
    (retract n (puncturedCoordinate n x)).val.weights i.succ - b n =
    ((1 - (t : ℝ)) + (t : ℝ) * scale (puncturedCoordinate n x)) * (x.val.weights i.succ - b n)
  linear_combination (t : ℝ) * hi

/-- Restriction of the radial deformation to the punctured simplex. Its points are
convex combinations of the initial simplex point and its boundary projection. -/
def simplexHomotopy (n : ℕ) : (ContinuousMap.id (PuncturedSimplex n)).Homotopy
    ((simplexInclusion n).comp ((retract n).comp (puncturedCoordinate n))) where
  toFun tx := ⟨interpolate tx.1 tx.2.val (retract n (puncturedCoordinate n tx.2)).val, by
    intro h
    apply (homotopy n (tx.1, puncturedCoordinate n tx.2)).property
    rw [← coordinate_interpolate, h, coordinate_center]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [(coordinate_embedding n).continuous_iff]
    change Continuous (fun tx : unitInterval × PuncturedSimplex n =>
      coordinate n (interpolate tx.1 tx.2.val (retract n (puncturedCoordinate n tx.2)).val))
    simp_rw [coordinate_interpolate]
    exact continuous_subtype_val.comp ((homotopy n).continuous.comp
      (continuous_fst.prodMk ((puncturedCoordinate n).continuous.comp continuous_snd)))
  map_zero_left x := by
    apply Subtype.ext
    apply (coordinate_embedding n).injective
    rw [coordinate_interpolate]
    exact congrArg Subtype.val ((homotopy n).map_zero_left (puncturedCoordinate n x))
  map_one_left x := by
    apply Subtype.ext
    apply (coordinate_embedding n).injective
    rw [coordinate_interpolate]
    exact congrArg Subtype.val ((homotopy n).map_one_left (puncturedCoordinate n x))

theorem simplexHomotopy_fixes {n} (t : unitInterval) (s : Boundary n) :
    simplexHomotopy n (t, simplexInclusion n s) = simplexInclusion n s := by
  apply Subtype.ext
  apply (coordinate_embedding n).injective
  change coordinate n (interpolate _ _ _) = _
  rw [coordinate_interpolate]
  exact congrArg Subtype.val (homotopy_fixes t s)

end IndependentOrientation.Radial
