import EmbeddedSurfaces.Surface.FillChain

/-! Complement of the ordered chain in the polynomial double. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Cycles
variable {g : ℕ}

def complement (g : ℕ) : Set (surface g) := (⋃ k : Fin (2*g), range (curve k))ᶜ

theorem complement_iff (p : surface g) : p∈complement g ↔
    (∀ i, p∉range (holeCycle i)) ∧ (∀ i, p∉range (gap i).seam) := by
  simp only [complement,mem_compl_iff,mem_iUnion,not_exists]
  constructor
  · intro h
    constructor
    · intro i; let k : Fin (2*g) := ⟨2*i.val,by have:=i.isLt; omega⟩
      have hk : curve k=holeCycle i := by
        unfold curve; change (if (2*i.val)%2=0 then _ else _)=_; rw [if_pos (by omega)]
        congr 1; apply Fin.ext; dsimp [k]; omega
      exact hk ▸ h k
    · intro i; let k : Fin (2*g) := ⟨2*i.val+1,by have:=i.isLt; omega⟩
      have hk : curve k=(gap i).seam := by
        unfold curve; change (if (2*i.val+1)%2=0 then _ else _)=_; rw [if_neg (by omega)]
        congr 2; apply Fin.ext; dsimp [k]; omega
      exact hk ▸ h k
  · rintro ⟨a,b⟩ k
    unfold curve; split <;> first | apply a | apply b

private theorem miss_hole {p : surface g} {i : Fin g} : p∉range (holeCycle i) ↔ 0<hole i (xy p.val) := by
  rw [hole_range]
  have hd := (surface_domain p).2 i
  constructor
  · intro h; by_contra! z
    have he:=le_antisymm z hd
    have pf : profile g (xy p.val)=0 := by rw [profile,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),he]; ring
    have hh:=sub_eq_zero.mp p.property
    change p.val.2.2^2=profile g (xy p.val) at hh
    rw [pf] at hh; apply h
    refine ⟨by nlinarith,?_⟩
    change (p.val.1-center i)^2+p.val.2.1^2-1=0 at he
    linarith
  · rintro h ⟨_,e⟩
    change 0<(p.val.1-center i)^2+p.val.2.1^2-1 at h
    linarith

private theorem split_at {p : surface g} (y : p.val.2.1=0) {i : Fin g} (h : 0<hole i (xy p.val)) :
    p.val.1<center i-1 ∨ center i+1<p.val.1 := by
  change 0<(p.val.1-center i)^2+p.val.2.1^2-1 at h
  rw [y] at h
  by_contra! n
  nlinarith [mul_nonneg (sub_nonneg.mpr n.1) (sub_nonneg.mpr n.2)]

private theorem axis_covered (hg : 0<g) (p : surface g) (y : p.val.2.1=0) (pos : ∀ i : Fin g, 0<hole i (xy p.val))
    (right : 2≤p.val.1) : ∃ i, p∈range (gap i).seam := by
  let lows:=Finset.univ.filter (fun i : Fin g => center i+1≤p.val.1)
  have test (i : Fin g) : i∈lows ↔ center i+1≤p.val.1 := by simp [lows]
  let first : Fin g:=⟨0,hg⟩
  have nonempty : lows.Nonempty := by
    refine ⟨first,(test first).mpr ?_⟩
    rcases split_at y (pos first) with h|h
    · norm_num [first,center] at h; linarith
    · exact h.le
  let i:=lows.max' nonempty
  refine ⟨i,((gap i).seam_range p).mpr ⟨y,gap_lo i ▸ (test i).mp (lows.max'_mem nonempty),?_⟩⟩
  by_cases n : i.val+1<g
  · let j : Fin g:=⟨i.val+1,n⟩
    rw [consecutive_end (i:=i) (j:=j) rfl]
    rcases split_at y (pos j) with h|h
    · exact h.le
    · have ord : j ≤ i := lows.le_max' _ ((test j).mpr h.le)
      exact False.elim ((not_le_of_gt (show i<j by exact Nat.lt_succ_self _)) ord)
  · have hi : g=i.val+1 := by have:=i.isLt; omega
    have eqn : center i+3=radius g := by
      have hn : (g:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast hi
      unfold center radius; linarith
    rw [gap_hi,if_neg n,eqn]
    have outer := (surface_domain p).1
    change 0≤(radius g)^2-p.val.1^2-p.val.2.1^2 at outer
    exact (abs_le.mp (by rw [←abs_of_pos (radius_pos g),←sq_le_sq]; nlinarith [sq_nonneg p.val.2.1])).2

theorem coordinates (hg : 0<g) (p : surface g) : p∈complement g ↔
    (∀ i : Fin g, 0<hole i (xy p.val)) ∧ (p.val.1<2 ∨ p.val.2.1≠0) := by
  rw [complement_iff]; simp only [miss_hole]
  constructor
  · rintro ⟨h,k⟩; refine ⟨h,?_⟩
    by_contra! n
    obtain ⟨i,hi⟩:=axis_covered hg p n.2 h n.1
    exact k i hi
  · rintro ⟨h,k⟩; refine ⟨h,fun i e => ?_⟩
    have a := ((gap i).seam_range p).mp e
    rcases k with x|y
    · have z := a.2.1
      rw [gap_lo] at z
      unfold center at z
      have : 0≤(i.val:ℝ) := by positivity
      linarith
    · exact y a.1

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.coordinates
