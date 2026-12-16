module

public import Brunnian.Bouquet.Vertical

/-!
# The vertical part is the one-point union of the higher spheres
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Filter Topology Function Appendix
open scoped OnePoint

variable {n m : ℕ} {i j : Fin (m-1)}

def readBar (z : ↥(bars n m)) (j : Fin (m-1)) : S (n+1) :=
  z.val.elim (pole (n+1)) fun p =>
    if p.1 = divider (m := m) j then onePointSphere n p.2 else pole (n+1)

@[simp] theorem readBar_common (n : ℕ) (j : Fin (m-1)) :
    readBar (common n m) j = pole (n+1) := rfl

theorem readBar_vertical (i j : Fin (m-1)) (v : OnePoint (E (n+1))) :
    readBar (vertical (m := m) n i v) j =
      if i = j then onePointSphere n v else pole (n+1) := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v =>
    change (if divider (m := m) i = divider (m := m) j then _ else _) = _
    simp only [divider_inj.eq_iff]

theorem readBar_continuous (n : ℕ) (j : Fin (m-1)) :
    Continuous (fun z : ↥(bars n m) => readBar z j) := by
  apply continuous_bars
  intro i
  simp only [comp_def,readBar_vertical]
  split_ifs
  · exact (onePointSphere n).continuous
  · exact continuous_const

theorem readBar_support (z : ↥(bars n m)) (i j : Fin (m-1))
    (hi : readBar z i ≠ pole (n+1)) (hj : readBar z j ≠ pole (n+1)) : i = j := by
  rcases bars_cases z with rfl|⟨k,v,rfl⟩
  · exact (hi rfl).elim
  have a : k = i := by
    by_contra ne
    rw [readBar_vertical,ite_eq_right ne] at hi
    exact hi rfl
  have b : k = j := by
    by_contra ne
    rw [readBar_vertical,ite_eq_right ne] at hj
    exact hj rfl
  exact a.symm.trans b

def readCluster (n m : ℕ) : C(↥(bars n m),Cluster n m) :=
  ⟨fun z => ⟨readBar z,readBar_support z⟩,
    (continuous_pi fun j => readBar_continuous n j).subtype_mk _⟩

theorem finite_ne_pole (v : E (n+1)) : onePointSphere n v ≠ pole (n+1) :=
  fun h => OnePoint.coe_ne_infty v ((onePointSphere n).injective (h.trans
    (onePointSphere_infty n).symm))

theorem readCluster_injective (n m : ℕ) : Injective (readCluster n m) := by
  intro z w h
  have ht (i : Fin (m-1)) : readBar z i = readBar w i :=
    congrArg (fun y : Cluster n m => y.val i) h
  rcases bars_cases z with rfl|⟨i,v,rfl⟩ <;> rcases bars_cases w with rfl|⟨j,u,rfl⟩
  · rfl
  · have e := ht j
    rw [readBar_common,readBar_vertical,ite_eq_left rfl] at e
    exact (finite_ne_pole u e.symm).elim
  · have e := ht i
    rw [readBar_common,readBar_vertical,ite_eq_left rfl] at e
    exact (finite_ne_pole v e).elim
  · have e := ht i
    rw [readBar_vertical,ite_eq_left rfl,readBar_vertical] at e
    split at e
    next hji =>
      subst j
      exact congrArg (vertical (m := m) n i) ((onePointSphere n).injective e)
    next => exact (finite_ne_pole v e).elim

theorem readCluster_surjective (n m : ℕ) : Surjective (readCluster n m) := by
  intro y
  by_cases h : ∀ j, y.val j = pole (n+1)
  · exact ⟨common n m,Subtype.ext (funext fun j => (h j).symm)⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨vertical n i ((onePointSphere n).symm (y.val i)),Subtype.ext ?_⟩
  funext j
  change readBar _ _ = _
  rw [readBar_vertical]
  split
  next e => subst j; exact (onePointSphere n).apply_symm_apply _
  next e => exact (by_contra fun ne => e (y.property i j hi ne)).symm

def barHomeo (n m : ℕ) : ↥(bars n m) ≃ₜ Cluster n m := by
  let e := Equiv.ofBijective (readCluster n m) ⟨readCluster_injective n m,readCluster_surjective n m⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (readCluster n m).continuous

@[simp] theorem barHomeo_common (n m : ℕ) :
    barHomeo n m (common n m) = clusterBase n m := rfl

end Brunnian.Bouquet
