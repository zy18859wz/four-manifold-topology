import EmbeddedSurfaces.Geometry.SeedLevelOrbitLocal
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! Each regular component is one orbit, with a nonzero discrete period group. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
variable {g : ℕ} (D : Data g)

@[simp] theorem at_zero (p : D.Curve) : orbit D p 0 = p := Subtype.ext (initial D p.val)

theorem add (p : D.Curve) (t u : ℝ) : orbit D (orbit D p t) u = orbit D p (u+t) :=
  Subtype.ext (add_time D p.val t u)

theorem clopen (p : D.Curve) : IsClopen (range (orbit D p)) := by
  refine ⟨isOpen_compl_iff.mp ?_,(localDiffeomorph D p).isOpen_range⟩
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  refine ⟨range (orbit D q),?_,(localDiffeomorph D q).isOpen_range,⟨0,at_zero D q⟩⟩
  rintro y ⟨u,rfl⟩ ⟨t,h⟩
  apply hq
  refine ⟨-u+t,?_⟩
  rw [← add, h, add,neg_add_cancel,at_zero]

theorem range_component (p : D.Curve) : range (orbit D p) = connectedComponent p :=
  Subset.antisymm ((isConnected_range (orbit D p).continuous).subset_connectedComponent ⟨0,at_zero D p⟩)
    ((clopen D p).connectedComponent_subset ⟨0,at_zero D p⟩)

def periods (p : D.Curve) : AddSubgroup ℝ where
  carrier := {a | Periodic (orbit D p) a}
  zero_mem' := by simp [Periodic]
  add_mem' := fun h k => Periodic.add_period h k
  neg_mem' := fun h => Periodic.neg h

theorem eq_iff_period (p : D.Curve) (a b : ℝ) : orbit D p a = orbit D p b ↔ a-b ∈ periods D p := by
  refine ⟨periodic_of_return D p,fun h => ?_⟩
  simpa using (show Periodic (orbit D p) (a-b) from h) b

private theorem not_all_periods (p : D.Curve) : ¬ (∀ a, a ∈ periods D p) := by
  intro all
  have const : trajectory D p.val = fun _ => p.val := by
    funext a
    exact congrArg Subtype.val (((eq_iff_period D p a 0).mpr (all _)).trans (at_zero D p))
  have h := (trajectory_derivative D p.val 0).deriv
  rw [const,deriv_const] at h
  exact field_regular D p h.symm

private theorem exists_period (p : D.Curve) : ∃ T : ℝ, T ≠ 0 ∧ T ∈ periods D p := by
  have noninj : ¬ Injective (orbit D p) := by
    intro inj
    have emb := IsOpenEmbedding.of_continuous_injective_isOpenMap (orbit D p).continuous inj (localDiffeomorph D p).isOpenMap
    have closed : IsClosedEmbedding (orbit D p) := ⟨emb.isEmbedding,(clopen D p).isClosed⟩
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) closed.compactSpace
  rw [Function.Injective] at noninj
  push Not at noninj
  obtain ⟨a,b,same,ne⟩ := noninj
  exact ⟨a-b,sub_ne_zero.mpr ne,(eq_iff_period D p a b).mp same⟩

/-- The increasing time parametrization has a positive fundamental period. -/
theorem period_exists (p : D.Curve) : ∃ T : ℝ, 0 < T ∧ AddSubgroup.zmultiples T = periods D p := by
  have closed : IsClosed (periods D p : Set ℝ) := by
    have eqn : (periods D p : Set ℝ) = {t | orbit D p t = orbit D p 0} := by
      ext t; simpa using (eq_iff_period D p t 0).symm
    rw [eqn]; exact isClosed_eq (orbit D p).continuous continuous_const
  have nd : ¬ Dense (periods D p : Set ℝ) := by
    intro dense
    apply not_all_periods D p
    intro t
    rw [← SetLike.mem_coe,← closed.closure_eq]
    exact dense t
  obtain ⟨c,hc⟩ := ((periods D p).isAddCyclic_iff_exists_zmultiples_eq).mp
    ((periods D p).dense_or_isCyclic.resolve_left nd)
  have nz : c ≠ 0 := by
    rintro rfl
    obtain ⟨T,ne,mem⟩ := exists_period D p
    rw [← hc] at mem
    exact ne (by simpa using mem)
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact ⟨-c,neg_pos.mpr neg,AddSubgroup.zmultiples_neg.trans hc⟩
  · exact ⟨c,pos,hc⟩

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.range_component
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.period_exists
