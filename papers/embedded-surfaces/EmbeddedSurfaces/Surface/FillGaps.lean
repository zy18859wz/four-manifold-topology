import EmbeddedSurfaces.Surface.FillSpan

/-! The g gaps chosen on the x-axis start on the right side of each hole.
The last gap ends on the outer seam. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped BigOperators
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
variable {g : ℕ}

private theorem hole_pos {k : Fin g} {x : ℝ} (h : x<center k-1 ∨ center k+1<x) :
    0<hole k (x,0) := by
  have hp : hole k (x,0)=(x-center k-1)*(x-center k+1) := by unfold hole; dsimp; ring
  rw [hp]
  rcases h with h|h
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

private theorem consecutive {i j : Fin g} (h : j.val=i.val+1) : center j=center i+3 := by
  unfold center; push_cast [h]; ring

private def between (i j : Fin g) (h : j.val=i.val+1) : Span g where
  lo := center i+1
  hi := center j-1
  ordered := by linarith [consecutive h]
  factor := fun x => outer g (x,0)*(x-center i+1)*(center j-x+1)*
    ∏ k ∈ (Finset.univ.erase i).erase j, hole k (x,0)
  continuous := by unfold hole outer; fun_prop
  positive := by
    rintro x ⟨lo,hi⟩
    have ho : 0<outer g (x,0) := by
      have a := center_margin j; have b := center_pos i
      change 0< (radius g)^2-x^2-0^2
      nlinarith [mul_pos (show 0<radius g-x by linarith) (show 0<radius g+x by linarith [radius_pos g])]
    apply mul_pos (mul_pos (mul_pos ho (by linarith)) (by linarith))
    apply Finset.prod_pos
    intro k hk
    obtain ⟨kj,ki,-⟩:=by simpa only [Finset.mem_erase,Finset.mem_univ] using hk
    by_cases p : k < i
    · exact hole_pos (Or.inr (by linarith [Cycles.gap p]))
    · have p' : j < k := by apply Fin.mk_lt_mk.mpr; change ¬ k.val < i.val at p; have f := Fin.val_ne_of_ne ki; have e:=Fin.val_ne_of_ne kj; omega
      exact hole_pos (Or.inl (by linarith [Cycles.gap p']))
  profile_eq := by
    intro x
    have ji : j≠i := fun e => by have := congrArg Fin.val e; omega
    have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩
    rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ hj]
    unfold hole; dsimp; ring

private def terminal (i : Fin g) (h : g=i.val+1) : Span g where
  lo := center i+1
  hi := radius g
  ordered := by linarith [center_margin i]
  factor := fun x => (radius g+x)*(x-center i+1)* ∏ k ∈ Finset.univ.erase i, hole k (x,0)
  continuous := by unfold hole; fun_prop
  positive := by
    rintro x ⟨lo,hi⟩
    apply mul_pos (mul_pos (by linarith [radius_pos g,center_pos i]) (by linarith))
    apply Finset.prod_pos
    intro k hk
    have ki := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
    have p : k < i := by apply Fin.mk_lt_mk.mpr; omega
    exact hole_pos (Or.inr (by linarith [Cycles.gap p]))
  profile_eq := by
    intro x
    rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    unfold outer hole; dsimp; ring

def gap (i : Fin g) : Span g := if h : i.val+1<g then between i ⟨_,h⟩ rfl
  else terminal i (by have := i.isLt; omega)

theorem gap_lo (i : Fin g) : (gap i).lo=center i+1 := by unfold gap; split <;> rfl

theorem gap_hi (i : Fin g) : (gap i).hi=center i+(if i.val+1<g then 2 else 3) := by
  unfold gap
  split_ifs with h
  · change center (⟨i.val+1,h⟩ : Fin g)-1=center i+2
    rw [consecutive (i:=i) (j:=⟨_,h⟩) rfl]; ring
  · change radius g=center i+3
    have e : g=i.val+1 := by have := i.isLt; omega
    have en : (g:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast e
    unfold radius center; linarith

theorem consecutive_end {i j : Fin g} (h : j.val=i.val+1) : (gap i).hi=center j-1 := by
  rw [gap_hi,if_pos (h ▸ j.isLt),consecutive h]; ring

theorem gap_right {i j : Fin g} (h : i<j) : (gap i).hi ≤ center j-1 := by
  have next : i.val+1<g := lt_of_le_of_lt (Nat.succ_le_of_lt h) j.isLt
  rw [gap_hi,if_pos next]; linarith [Cycles.gap h]

theorem gap_strict {i j : Fin g} (h : i.val+1<j.val) : (gap i).hi<center j-1 := by
  let k : Fin g := ⟨i.val+1,lt_trans h j.isLt⟩
  have hk : k<j := h
  rw [consecutive_end (i:=i) (j:=k) rfl]
  linarith [Cycles.gap hk]

theorem gaps_disjoint {i j : Fin g} (ne : i≠j) : Disjoint (range (gap i).seam) (range (gap j).seam) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have a:=((gap i).seam_range p).mp hp
  have b:=((gap j).seam_range p).mp hq
  rcases lt_or_gt_of_ne ne with h|h
  · exact (not_le_of_gt (by rw [gap_lo]; linarith [gap_right h] : (gap i).hi<(gap j).lo)) (b.2.1.trans a.2.2)
  · exact (not_le_of_gt (by rw [gap_lo]; linarith [gap_right h] : (gap j).hi<(gap i).lo)) (a.2.1.trans b.2.2)

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.gaps_disjoint
