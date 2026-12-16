module

public import Brunnian.DiskProduct.Planar

/-!
# Path connectedness of the disk with holes

The circle extension also permits a detour around one round hole,
leaving the path unchanged outside that hole. The detours preserve
avoidance of all earlier holes because the closed disks are disjoint.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function unitInterval

theorem detour {a b : ℂ} (c : ℂ) {r : ℝ} (hr : 0 < r)
    (ha : r ≤ dist a c) (hb : r ≤ dist b c) (p : Path a b) :
    ∃ q : Path a b, ∀ t, (q t = p t ∧ r ≤ dist (p t) c) ∨ dist (q t) c = r := by
  obtain ⟨g,hg⟩ := circle_extension (fun t => r⁻¹ • (p t - c)) (by fun_prop)
  let w : I → ℂ := fun t => c + r • (g t : ℂ)
  have cw : Continuous w := by unfold w; fun_prop
  have dw (t : I) : dist (w t) c = r := by
    simp [w,dist_eq_norm,Real.norm_of_nonneg hr.le]
  have agree (t : I) (h : dist (p t) c = r) : w t = p t := by
    have e : ‖r⁻¹ • (p t - c)‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← dist_eq_norm,h,
        inv_mul_cancel₀ hr.ne']
    rw [show w t = c + r • (g t : ℂ) from rfl,hg _ e,smul_smul,mul_inv_cancel₀ hr.ne',
      one_smul,add_sub_cancel]
  let f (t : I) := if r ≤ dist (p t) c then p t else w t
  have cf : Continuous f := by
    let A := {t | r ≤ dist (p t) c}
    let B := {t | dist (p t) c ≤ r}
    have u : A ∪ B = univ := eq_univ_of_forall fun t => le_total r (dist (p t) c)
    rw [← continuousOn_univ,← u]
    have e : EqOn f p A := fun _ h => ite_eq_left h
    have d : EqOn f w B := by
      intro t ht
      by_cases h : r ≤ dist (p t) c
      · exact (e h).trans (agree t (le_antisymm ht h)).symm
      · exact ite_eq_right h
    exact (p.continuous.continuousOn.congr e).union_of_isClosed (cw.continuousOn.congr d)
      (isClosed_le continuous_const (p.continuous.dist continuous_const))
      (isClosed_le (p.continuous.dist continuous_const) continuous_const)
  refine ⟨⟨⟨f,cf⟩,by simp [f,ha],by simp [f,hb]⟩,fun t => ?_⟩
  change (f t = p t ∧ r ≤ dist (p t) c) ∨ dist (f t) c = r
  by_cases h : r ≤ dist (p t) c
  · exact Or.inl ⟨ite_eq_left h,h⟩
  · exact Or.inr ((congrArg (fun z => dist z c) (show f t = w t from ite_eq_right h)).trans (dw t))

namespace Holes
variable {ι : Type} (H : Holes ι)

theorem path_connected [Finite ι] : IsPathConnected H.R := by
  classical
  let _ := Fintype.ofFinite ι
  refine isPathConnected_iff.mpr ⟨⟨_,(H.point 1).property⟩,fun a ha b hb => ?_⟩
  have step (s : Finset ι) : ∃ p : Path a b, ∀ t, ‖p t‖ ≤ 1 ∧
      ∀ j ∈ s, H.r j ≤ dist (p t) (H.q j) := by
    induction s using Finset.induction_on with
    | empty =>
      have path := (convex_closedBall (0 : ℂ) 1).isPathConnected
        ⟨0,Metric.mem_closedBall_self zero_le_one⟩
      obtain ⟨p,hp⟩ := path.joinedIn a ha.1 b hb.1
      exact ⟨p,fun t => ⟨by simpa using hp t,by simp⟩⟩
    | @insert i s hi ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := detour (H.q i) (H.pos i)
        ((H.mem_R.mp ha).2 i) ((H.mem_R.mp hb).2 i) p
      refine ⟨q,fun t => ?_⟩
      rcases hq t with ⟨e,h⟩|e
      · rw [e]
        exact ⟨(hp t).1,fun j hj => (Finset.mem_insert.mp hj).elim
          (fun d => d.symm ▸ h) ((hp t).2 j)⟩
      · have hq' := Metric.mem_closedBall.mpr e.le
        refine ⟨(H.small_ball i hq').le,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact e.ge
        by_contra! h
        exact disjoint_left.mp (H.disjoint (fun k : i = j => hi (k.symm ▸ hj))) hq'
          (Metric.mem_closedBall.mpr h.le)
  obtain ⟨p,hp⟩ := step Finset.univ
  exact ⟨p,fun t => H.mem_R.mpr ⟨(hp t).1,fun j => (hp t).2 j (Finset.mem_univ _)⟩⟩

end Holes

variable {X : Type} [TopologicalSpace X] {B : Set X}

theorem path_to_section (B : Set X) (p : P B) (c : Circle) :
    Joined p (first B (p.val.1,c)) := by
  rcases p with ⟨⟨x,y⟩,hy⟩
  by_cases h : x ∈ B
  · let _ : ContractibleSpace Disk := disk_contractible
    let q := PathConnectedSpace.somePath y (edge c)
    exact ⟨q.map ((second B).continuous.comp (continuous_const.prodMk continuous_id :
      Continuous (fun z : Disk => ((⟨x,h⟩ : B),z))))⟩
  · have u : y.val ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      exact hy.resolve_left h
    let z : Circle := ⟨y.val,u⟩
    exact ⟨(PathConnectedSpace.somePath z c).map
      ((first B).continuous.comp (fiber x).continuous)⟩

theorem connected_P [PathConnectedSpace X] (B : Set X) : PathConnectedSpace (P B) := by
  let u := first B
  have e (p q : P B) : Joined p q := by
    have j := (PathConnectedSpace.joined (p.val.1,(1 : Circle)) (q.val.1,1)).map u.continuous
    exact (path_to_section B p 1).trans (j.trans (path_to_section B q 1).symm)
  exact ⟨⟨u (Classical.arbitrary X,1)⟩,e⟩

end Brunnian.DiskProduct
