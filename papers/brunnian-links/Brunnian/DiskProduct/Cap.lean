module

public import Brunnian.DiskProduct.Realization

/-!
# Two copies of the disk tube in the sphere tube

Drop the last coordinate on D² × S². Each closed hemisphere then gives
the block D² × D², glued to the other along the outer side of its second
factor. The zero section projects to the core and the intrinsic interior
to the open normal disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative KnotUnits Stereo

def drop (p : V) := pt (p 0) (p 1) (p 2) (p 3) 0

theorem drop_cont : Continuous drop := by
  apply continuous_pi
  intro i
  simp only [drop,pt]
  split_ifs <;> fun_prop

theorem drop_fst (p : V) : squareSum 0 2 (drop p) = squareSum 0 2 p := by
  rw [squareSum02,squareSum02]
  rfl

theorem drop_snd (p : V) : squareSum 2 4 (drop p) + p 4^2 = squareSum 2 5 p := by
  rw [squareSum25]
  have e : squareSum 2 4 (drop p) = p 2 ^ 2 + p 3 ^ 2 := by
    norm_num [squareSum,Fin.sum_univ_succ]
    rfl
  rw [e]

theorem drop_mem {p : V} (hp : p ∈ cap) : drop p ∈ block :=
  ⟨pt_plane4 _ _ _ _,(drop_fst p).le.trans hp.2.1,by linarith [drop_snd p,hp.2.2,sq_nonneg (p 4)]⟩

theorem drop_edge {p : V} (hp : p ∈ cap) : squareSum 2 4 (drop p) = 1 ↔ p 4 = 0 := by
  have e := (drop_snd p).trans hp.2.2
  constructor
  · intro h; nlinarith
  · intro h; rw [h] at e;linarith

theorem drop_belt : belt = {p ∈ cap | drop p ∈ core} := by
  ext p
  exact ⟨fun h => ⟨h.1,drop_mem h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem drop_inside : int4 cap = {p ∈ cap | drop p ∈ normalOpen} := by
  ext p
  have eq := edge_cap sphere4_interior
  constructor
  · intro h
    have hc := inside_subset h
    refine ⟨hc,drop_mem hc,?_⟩
    rw [drop_fst]
    exact lt_of_le_of_ne hc.2.1 (fun e =>
      (show p ∈ bd4 cap from eq.ge ⟨hc.1,e,hc.2.2⟩).2 h)
  · rintro ⟨hp,_,h⟩
    by_contra n
    have he : p ∈ Brunnian.seam := eq.le ⟨hp,n⟩
    rw [drop_fst] at h
    exact h.ne he.2.1

theorem drop_lift {p : V} (hp : p ∈ block) :
    (∃ x ∈ cap, 0 ≤ x 4 ∧ drop x = p) ∧ (∃ x ∈ cap, x 4 ≤ 0 ∧ drop x = p) := by
  let a := √(1 - squareSum 2 4 p)
  have b : 0 ≤ a := Real.sqrt_nonneg _
  have e : a^2 = 1 - squareSum 2 4 p := Real.sq_sqrt (sub_nonneg.mpr hp.2.2)
  let x (t : ℝ) := pt (p 0) (p 1) (p 2) (p 3) t
  have u (t : ℝ) : drop (x t) = p := unpack4 hp.1
  have k {t : ℝ} (h : t^2 = a^2) : x t ∈ cap := by
    refine ⟨pt_plane _ _ _ _ _,?_,?_⟩
    · rw [← drop_fst,u]; exact hp.2.1
    · rw [← drop_snd,u]
      change squareSum 2 4 p + t^2 = 1
      linarith
  exact ⟨⟨_,k (t := a) rfl,b,u a⟩,⟨_,k (neg_sq _),neg_nonpos.mpr b,u (-a)⟩⟩

theorem drop_unique {p q : V} (hp : p ∈ cap) (hq : q ∈ cap)
    (e : drop p = drop q) (h : 0 ≤ p 4 * q 4) : p = q := by
  have a := (drop_snd p).trans hp.2.2
  have b := (drop_snd q).trans hq.2.2
  rw [e] at a
  have c : p 4 = q 4 := by
    have d : p 4 ^ 2 = q 4 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with he|he
    · exact he
    · rw [he] at h
      nlinarith
  have u : ∀ x ∈ cap, pt (drop x 0) (drop x 1) (drop x 2) (drop x 3) (x 4) = x :=
    fun _ hx => Stereo.unpack hx.1
  exact (u p hp).symm.trans (by rw [e,c,u q hq])

end Brunnian.DiskProduct
