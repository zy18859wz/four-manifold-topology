import SurfaceConcordance.GraphSixComplement

/-! The cyclic permutation of the sheets makes the complement path
connected. The argument uses actual paths and does not require an ambient
orientation or a signed intersection pairing. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

theorem along_rest (hd : 0 < d) (u : Cycle)
    (h : column ((1,0),u) ∉ sheets d) :
    JoinedIn (sheets d)ᶜ (column ((1,0),u)) (column ((0,0),u)) := by
  rw [column_eq] at h
  rw [column_eq,column_eq]
  by_cases e : rep u ≤ 1/2
  · simp only [climb,e,↓reduceIte] at h ⊢
    obtain ⟨conn,sub⟩ := in_left (upper_rest 0) _ hd h
    exact (conn.joinedIn _ ⟨_,upper_rest 0,rfl⟩ _ ⟨_,lower_rest 0,rfl⟩).mono sub
  · simp only [climb,e,(rep_range u).2.le,↓reduceIte]
    obtain ⟨conn,sub⟩ := in_right (clip (2-2*rep u)) hd
    exact (conn.joinedIn _ ⟨_,upper_rest 0,rfl⟩ _ ⟨_,lower_rest 0,rfl⟩).mono sub

theorem lift_low (d i) : realLift d i 0 = level d i := by
  simp [realLift,beta_low (show (0:ℝ) ≤ 1/3 by norm_num)]

theorem lift_high (d i) : realLift d i 1 = next d i := by
  simp [realLift,beta_high (show (1:ℝ) ∈ Icc (2/3:ℝ) 1 by norm_num)]

theorem interval_shift {i : ℕ} (hi : i+1 < d) :
    Ioo (realLift d i 1) (rear d i 1) =
      Ioo (realLift d (i+1) 0) (rear d (i+1) 0) := by
  have a : realLift d i 1 = realLift d (i+1) 0 := by
    rw [lift_high,lift_low,next,ite_eq_left hi]
  rw [a,rear,ite_eq_left hi,lift_high,rear]
  simp only [lift_low,next]

theorem adjacent {i : ℕ} (hi : i+1 < d) :
    ∃ x ∈ gap (⟨i,by omega⟩ : Fin d), ∃ y ∈ gap (⟨i+1,hi⟩ : Fin d),
      JoinedIn (sheets d)ᶜ x y := by
  obtain ⟨r,h,k⟩ := exists_between (rear_gt (⟨i,by omega⟩ : Fin d) 1)
  have low : r ∈ Ioo (realLift d i 1) (rear d i 1) := ⟨h,k⟩
  have high := low
  rw [interval_shift hi] at high
  have mem : column ((1,0),ang r) ∈ gap (⟨i,by omega⟩ : Fin d) := ⟨(1,0),r,low,rfl⟩
  refine ⟨_,mem,column ((0,0),ang r),⟨(0,0),r,high,rfl⟩,?_⟩
  exact along_rest (by omega) _ (gap_free _ mem)

theorem all_gaps_joined (hd : 0 < d) {z : N}
    (h : z ∈ gap (⟨0,hd⟩ : Fin d)) (j : ℕ) (hj : j < d) :
    ∀ w ∈ gap (⟨j,hj⟩ : Fin d), JoinedIn (sheets d)ᶜ z w := by
  induction j with
  | zero =>
    intro w hw
    exact ((gap_connected _).joinedIn _ h _ hw).mono (gap_free _)
  | succ j ih =>
    intro w hw
    obtain ⟨x,hx,y,hy,path⟩ := adjacent hj
    exact ((ih (by omega) _ hx).trans path).trans
      (((gap_connected _).joinedIn _ hy _ hw).mono (gap_free _))

theorem sheets_nonseparating (hd : 0 < d) : IsPathConnected (sheets d)ᶜ := by
  obtain ⟨z,hz⟩ := (gap_connected (⟨0,hd⟩ : Fin d)).nonempty
  refine ⟨z,gap_free _ hz,?_⟩
  intro w hw
  obtain ⟨i,y,hy,j⟩ := reaches_gap hd hw
  exact (all_gaps_joined hd hz i.val i.isLt _ hy).trans j.symm

end SurfaceConcordance.GraphBuild.Cyclic
