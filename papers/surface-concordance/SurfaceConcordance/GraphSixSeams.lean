import SurfaceConcordance.GraphSixFinite

/-! Exact seam incidences of the closed cut and the inserted annulus.
The two local enumerations use opposite ends of the annular chart. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem rest_compact : IsCompact rest := by
  have cl : IsClosed outerArc := (isCompact_Icc.image ang.continuous).isClosed
  have closed : IsClosed cut := cl.preimage continuous_subtype_val.fst
  exact (closed.isCompact.image doubleTile.L.continuous).union
    (isCompact_range doubleTile.R.continuous)

theorem cover_base (s : Surface) : s ∈ rest ∨ s ∈ range B := by
  have e : s ∈ range doubleTile.L ∪ range doubleTile.R := by rw [doubleTile.exhaust]; trivial
  rcases e with ⟨x,rfl⟩|h
  · let r := AddCircle.equivIco (1:ℝ) (5/32) x.1.1
    have h : ang r.val = x.1.1 := AddCircle.coe_equivIco
    rcases le_total (7/32:ℝ) r.val with k|k
    · exact .inl (.inl ⟨x,⟨r.val,⟨k,by linarith [r.property.2]⟩,h⟩,rfl⟩)
    · let t : I := ⟨16*(r.val-5/32),by constructor <;> linarith [r.property.1]⟩
      have et : second t = r.val := by unfold second t; dsimp; ring
      right
      refine ⟨(t,x.1.2),congrArg doubleTile.L (Subtype.ext (Prod.ext ?_ rfl))⟩
      change ang (second t) = x.1.1
      rw [et,h]
  · exact .inl (.inr h)

theorem overlap (a : Ann) : B a ∈ rest ↔ a.1 = 0 ∨ a.1 = 1 := by
  constructor
  · intro mem
    have h : ang (second a.1) ∈ outerArc := by
      rcases mem with ⟨x,hx,h⟩|⟨x,h⟩
      · have e : x = parallelTile a := doubleTile.inj_left h
        subst x
        exact hx
      · obtain ⟨p,hp,_⟩ := (doubleTile.cross (parallelTile a) x).mp h.symm
        have hf : p.val.1 ∈ farArc := by
          rcases p.property with k|k
          · exact (points_between k.1).2
          · exact k.1
        have e : p.val.1 = ang (second a.1) := congrArg (fun z : Tile => z.1.1) hp
        obtain ⟨y,hy,eq⟩ := hf
        exact ⟨y,by constructor <;> linarith [hy.1,hy.2],eq.trans e⟩
    by_contra! e
    have lo : (0:ℝ) < a.1 := lt_of_le_of_ne a.1.property.1
      (fun he => e.1 (Subtype.ext he.symm))
    have hi : (a.1:ℝ) < 1 := lt_of_le_of_ne a.1.property.2 (fun he => e.2 (Subtype.ext he))
    obtain ⟨y,hy,eq⟩ := h
    have a₀ : 5/32 < second a.1 := by unfold second; linarith
    have a₁ : second a.1 < 7/32 := by unfold second; linarith
    have l : y ∈ Ico (second a.1) (second a.1 + 1) := by constructor <;> linarith [hy.1,hy.2]
    have r : second a.1 ∈ Ico (second a.1) (second a.1 + 1) := ⟨le_rfl,by linarith⟩
    have eq' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) l r).mp eq
    linarith [hy.1]
  · rcases a with ⟨y,u⟩
    change y = 0 ∨ y = 1 → _
    rintro (rfl|rfl)
    · exact lower_rest u
    · exact upper_rest u

theorem rotated_finish {d : ℕ} (i : Fin d) (u : Cycle) :
    bridge d i (1,u) = horizontal d (finRotate d i) (B (1,u)) := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    rcases i with ⟨j,hj⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [finRotate_of_lt h]
      exact finish (Nat.succ_lt_succ h) u
    · rw [finRotate_last']
      exact finish_last rfl u

def rimAt (y : I) : Set Surface := range (fun u : Cycle => B (y,u))
theorem rimAt_closed (y : I) : IsClosed (rimAt y) :=
  (isCompact_range (B.continuous.comp (continuous_const.prodMk continuous_id)
    (f:=fun u : Cycle => (y,u)))).isClosed

def Fits (d : ℕ) (U : Set Surface) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, ∀ a : Ann, B a ∈ rest → B a ∈ U →
    bridge d i a = horizontal d (σ i) (B a)

theorem fits_at (d : ℕ) (s : Surface) :
    ∃ U : Set Surface, ∃ σ : Equiv.Perm (Fin d), IsOpen U ∧ s ∈ U ∧ Fits d U σ := by
  by_cases h : s ∈ rimAt 1
  · have k : s ∉ rimAt 0 := by
      obtain ⟨u,rfl⟩ := h
      rintro ⟨v,e⟩
      have z : (0:I) = 1 := congrArg (fun a : Ann => a.1) (B_closed.injective e)
      exact zero_ne_one z
    refine ⟨_,finRotate d,(rimAt_closed 0).isOpen_compl,k,?_⟩
    rintro i ⟨y,u⟩ r hy
    have e : y = 0 ∨ y = 1 := (overlap _).mp r
    rcases e with rfl|rfl
    · exact (hy ⟨u,rfl⟩).elim
    · exact rotated_finish i u
  · refine ⟨_,Equiv.refl _,(rimAt_closed 1).isOpen_compl,h,?_⟩
    rintro i ⟨y,u⟩ r hy
    have e : y = 0 ∨ y = 1 := (overlap _).mp r
    rcases e with rfl|rfl
    · exact start i.isLt u
    · exact (hy ⟨u,rfl⟩).elim

end SurfaceConcordance.GraphBuild.Cyclic
