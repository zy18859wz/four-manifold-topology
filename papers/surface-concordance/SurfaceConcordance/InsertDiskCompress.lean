import SurfaceConcordance.InsertDiskCube

/-! Support compression in a characteristic cube. -/
noncomputable section
namespace SurfaceConcordance.Sphere.Disk
open Set Topology Metric
open scoped Classical
set_option maxHeartbeats 800000
variable {X : Type*} [TopologicalSpace X]

theorem compress (D B : C(Box,X)) (bd : ∀ z ∈ Cube.boundary (Fin 3), B z = D z)
    (V : Set Box) (op : IsOpen V) (inside : mid ∈ V) :
    ∃ C : C(Box,X), B.HomotopicRel C (Cube.boundary (Fin 3)) ∧ ∀ z ∉ V, C z = D z := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds inside)
  obtain ⟨r,hr,hrb⟩ := exists_between (lt_min hε (by norm_num : (0:ℝ)<1/2))
  obtain ⟨le,lt⟩ := lt_min_iff.mp hrb
  have sub' : closedBall mid r ⊆ V := (closedBall_subset_ball le).trans sub
  let f := stretch r hr
  let U := ball mid r
  have bd' (z : Box) (hz : z ∈ Cube.boundary (Fin 3)) : f z = z :=
    stretch_boundary r hr lt z hz
  obtain ⟨p,p0,p1,bnd⟩ := exists_continuous_zero_one_of_isClosed isClosed_closedBall
    op.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr sub')
  let t : C(I × Box,I) := ⟨fun u => u.1 * ⟨p u.2,bnd _⟩,by fun_prop⟩
  have po (u : I × Box) (hu : u.2 ∈ closedBall mid r) : t u = 0 := by
    have eq : (⟨p u.2,bnd _⟩ : I) = 0 := Subtype.ext (p0 hu)
    change u.1 * _ = _
    rw [eq,mul_zero]
  let k := lerp f (ContinuousMap.id _) t
  have fix (u : I × Box) (hu : u.2 ∈ Cube.boundary (Fin 3)) : k u = u.2 :=
    lerp_fix _ _ _ u (bd' _ hu)
  let h (u : I × Box) := if u.2 ∈ U then B (f u.2) else D (k u)
  have hc : Continuous h := by
    apply Continuous.if _ (B.continuous.comp (f.continuous.comp continuous_snd)) (D.continuous.comp k.continuous)
    intro u hu
    have m : u.2 ∈ frontier U :=
      (continuous_snd : Continuous (Prod.snd : I × Box → _)).frontier_preimage_subset U hu
    rw [frontier,isOpen_ball.interior_eq] at m
    have hm := closure_ball_subset_closedBall m.1
    have l : r ≤ dist u.2 mid := le_of_not_gt m.2
    have et : k u = f u.2 := lerp_zero _ _ _ _ (po u hm)
    exact (bd _ (stretch_hits r hr u.2 l)).trans (congrArg D et.symm)
  let C : C(Box,X) := ⟨fun z => h (1,z),hc.comp (continuous_const.prodMk continuous_id)⟩
  have h₁ : B.HomotopicRel (B.comp f) (Cube.boundary (Fin 3)) := by
    let R := lerp (ContinuousMap.id Box) f (ContinuousMap.fst)
    refine ⟨{ toFun := B ∘ R
              continuous_toFun := B.continuous.comp R.continuous
              map_zero_left := fun z => congrArg B (lerp_zero _ _ _ _ rfl)
              map_one_left := fun z => congrArg B (lerp_one _ _ _ _ rfl)
              prop' := ?_ }⟩
    intro a z hz
    change B (R (a,z)) = _
    exact congrArg B ((lerp_fix _ _ _ (a,z) (bd' z hz).symm).trans (bd' z hz))
  refine ⟨C,h₁.trans ⟨{ toFun := h
                        continuous_toFun := hc
                        map_zero_left := ?_
                        map_one_left := fun z => rfl
                        prop' := ?_ }⟩,?_⟩
  · intro z
    have te : t (0,z) = 0 := zero_mul _
    have ke : k (0,z) = f z := lerp_zero _ _ _ _ te
    change (if z ∈ U then B (f z) else D (k (0,z))) = B (f z)
    split_ifs with hz
    · rfl
    · rw [ke]
      exact (bd _ (stretch_hits r hr _ (le_of_not_gt hz))).symm
  · intro a z hz
    change (if z ∈ U then B (f z) else D (k (a,z))) = B (f z)
    split_ifs
    · rfl
    · rw [fix (a,z) hz,bd' z hz,bd z hz]
  · intro z hz
    have ne : z ∉ U := fun m => hz (sub' (ball_subset_closedBall m))
    have te : t (1,z) = 1 := by
      have eq : (⟨p z,bnd _⟩ : I) = 1 := Subtype.ext (p1 hz)
      change (1:I) * _ = _
      rw [eq,one_mul]
    have ke : k (1,z) = z := lerp_one _ _ _ _ te
    change (if z ∈ U then B (f z) else D (k (1,z))) = _
    rw [ite_eq_right ne,ke]

end SurfaceConcordance.Sphere.Disk
