module

public import Cover

@[expose] public section
noncomputable section
namespace Niu

open scoped Classical

variable {G : Type} [Group G] (H : Subgroup G)

def coreLabel : G ⧸ H := (1 : G)

theorem core_iff (x : G) : (x : G ⧸ H) = coreLabel H ↔ x ∈ H := by
  rw [coreLabel, eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- Only the noncore orbits support this rule, since the core has stabilizer H. -/
structure ChartChoice where
  rep : G ⧸ H → G
  reps : ∀ i, (rep i : G ⧸ H) = i
  core : rep (coreLabel H) = 1
  move : ∀ (i : G ⧸ H), i ≠ coreLabel H → ∀ h ∈ H, rep (↑(h * rep i) : G ⧸ H) = h * rep i

namespace ChartChoice

def base (i : G ⧸ H) : G := Quotient.out (DoubleCoset.mk H H (Quotient.out i))

theorem via (x : G) : DoubleCoset.mk H H (Quotient.out (x : G ⧸ H)) = DoubleCoset.mk H H x := by
  apply (orbit_label H _ _).mpr
  exact ⟨1, H.one_mem, by rw [one_mul, QuotientGroup.out_eq']⟩

theorem base_same (x : G) {h : G} (hh : h ∈ H) :
    base H (h*x : G) = base H x := by
  have eq := (orbit_label H x (h*x)).mpr ⟨h,hh,rfl⟩
  rw [base,base,via,via,eq]

def Chosen (i : G ⧸ H) (x : G) : Prop :=
  (x : G ⧸ H) = i ∧ ∃ h ∈ H, x = h * base H i

theorem exists_chosen (i : G ⧸ H) : ∃ x, Chosen H i x := by
  have e : DoubleCoset.mk H H (base H i) = DoubleCoset.mk H H (Quotient.out i) :=
    Quotient.out_eq _
  obtain ⟨h,hh,he⟩ := (orbit_label H _ _).mp e
  exact ⟨_,he.trans (QuotientGroup.out_eq' _),h,hh,rfl⟩

theorem unique (hm : Malnormal H) {i : G ⧸ H} (hne : i ≠ coreLabel H)
    {x y : G} (hx : Chosen H i x) (hy : Chosen H i y) : x = y := by
  have hn : y ∉ H := fun he => hne (hy.1.symm.trans ((core_iff H y).mpr he))
  have hh : x * y⁻¹ ∈ H := by
    obtain ⟨a,ha,hx⟩ := hx.2
    obtain ⟨b,hb,hy⟩ := hy.2
    rw [hx,hy,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact H.mul_mem ha (H.inv_mem hb)
  exact mul_inv_eq_one.mp (noncore_free H hm hn hh (by rw [inv_mul_cancel_right,hy.1,hx.1]))

def select (i : G ⧸ H) : G :=
  if i = coreLabel H then 1 else (exists_chosen H i).choose

theorem selected {i : G ⧸ H} (h : i ≠ coreLabel H) : Chosen H i (select H i) := by
  rw [select, ite_eq_right h]
  exact (exists_chosen H i).choose_spec

theorem noncore_translate {i : G ⧸ H} {x h : G} (hh : h ∈ H) (hi : i ≠ coreLabel H)
    (hx : (x : G ⧸ H) = i) : (↑(h*x) : G ⧸ H) ≠ coreLabel H := by
  intro he
  apply hi
  rw [← hx,core_iff]
  exact (H.mul_mem_cancel_left hh).mp ((core_iff H _).mp he)

def fixed (hm : Malnormal H) : ChartChoice H where
  rep := select H
  reps i := by
    by_cases hi : i = coreLabel H
    · rw [select,ite_eq_left hi,hi]; rfl
    · exact (selected H hi).1
  core := ite_eq_left rfl
  move i hi h hh := by
    have hc := selected H hi
    have hn := noncore_translate H hh hi hc.1
    refine unique H hm hn (selected H hn) ⟨rfl,?_⟩
    obtain ⟨k,hk,he⟩ := hc.2
    refine ⟨h*k,H.mul_mem hh hk,?_⟩
    rw [base_same H _ hh,hc.1,he,mul_assoc]

end ChartChoice
end Niu
