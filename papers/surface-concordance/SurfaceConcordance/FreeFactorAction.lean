import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-! Section 6.2. Distinct factors can be separated just by the factor
retraction. The orbit representatives and the group decomposition below are
for the actual (possibly infinite) coset spaces. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction

variable {Γ : Type*} [Group Γ] (H K : Subgroup Γ)

/-- H intersects every conjugate of K trivially. -/
def Separated : Prop := ∀ (u h : Γ), h ∈ H → u⁻¹ * h * u ∈ K → h = 1

theorem stabilizer_eq_bot (sep : Separated H K) (x : Γ ⧸ K) :
    MulAction.stabilizer H x = ⊥ := by
  induction x using QuotientGroup.induction_on with
  | _ u =>
    refine bot_unique ?_
    intro h hm
    have e : (QuotientGroup.mk u : Γ ⧸ K) = QuotientGroup.mk ((h:Γ) * u) :=
      (MulAction.mem_stabilizer_iff.mp hm).symm
    have hu := QuotientGroup.eq.mp e
    rw [← mul_assoc] at hu
    exact Subgroup.mem_bot.mpr (Subtype.ext (sep u h h.property hu))

abbrev Reps := DoubleCoset.Quotient (H : Set Γ) K

def multiply (z : Reps H K × H × K) : Γ := z.2.1.val * z.1.out * z.2.2.val

theorem class_multiply (z : Reps H K × H × K) :
    DoubleCoset.mk H K (multiply H K z) = z.1 := by
  unfold multiply
  rw [DoubleCoset.mk_mul_mem,DoubleCoset.mk_mem_mul,DoubleCoset.out_eq']

theorem multiply_surjective : Function.Surjective (multiply H K) := by
  intro x
  let D := DoubleCoset.mk H K x
  obtain ⟨h,hh,k,hk,hx⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' D)
  exact ⟨(D,⟨h,hh⟩,⟨k,hk⟩),hx.symm⟩

theorem multiply_injective (sep : Separated H K) : Function.Injective (multiply H K) := by
  rintro ⟨D,h,k⟩ ⟨D',h',k'⟩ eq
  have e : D = D' := (class_multiply H K (D,h,k)).symm.trans
    ((congrArg (DoubleCoset.mk H K) eq).trans (class_multiply H K (D',h',k')))
  subst D'
  change (h:Γ) * D.out * k = (h':Γ) * D.out * k' at eq
  have ec : D.out⁻¹ * ((h':Γ)⁻¹ * h) * D.out = (k':Γ) * (k:Γ)⁻¹ := by
    calc
      _ = D.out⁻¹ * (h':Γ)⁻¹ * ((h:Γ) * D.out * k) * (k:Γ)⁻¹ := by group
      _ = _ := by rw [eq]; group
  have hh : h' = h := Subtype.ext (eq_of_inv_mul_eq_one
    (sep D.out _ (H.mul_mem (H.inv_mem h'.property) h.property)
      (ec.symm ▸ K.mul_mem k'.property (K.inv_mem k.property))))
  subst h'
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (mul_left_cancel eq)))

/-- The unique factorization x = h u k, with u the chosen representative
of the double coset. All choices of ordering in the proof are explicit. -/
def decomposition (sep : Separated H K) : (Reps H K × H × K) ≃ Γ :=
  Equiv.ofBijective (multiply H K) ⟨multiply_injective H K sep,multiply_surjective H K⟩

theorem decomposition_left (sep : Separated H K) (d : Reps H K) (a h : H) (k : K) :
    decomposition H K sep (d,a*h,k) = (a:Γ) * decomposition H K sep (d,h,k) := by
  change ((a:Γ) * h) * d.out * k = (a:Γ) * ((h:Γ) * d.out * k)
  group

theorem decomposition_right (sep : Separated H K) (d : Reps H K) (h : H) (k b : K) :
    decomposition H K sep (d,h,k*b) = decomposition H K sep (d,h,k) * (b:Γ) := by
  change (h:Γ) * d.out * ((k:Γ) * b) = (h:Γ) * d.out * k * b
  group

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
open Monoid.CoprodI

abbrev factor (i : ι) : Subgroup (Monoid.CoprodI G) :=
  (of : G i →* Monoid.CoprodI G).range

/-- Any subgroup of the original factor has trivial intersection with
every conjugate of any one of the new factors. -/
theorem separated_factors {i j : ι} (ne : j ≠ i) (L : Subgroup (G i)) :
    Separated (L.map (of : G i →* Monoid.CoprodI G)) (factor G j) := by
  classical
  let r : Monoid.CoprodI G →* G i := lift (Pi.mulSingle i (MonoidHom.id (G i)))
  have left : Function.LeftInverse r (of : G i →* Monoid.CoprodI G) := of_leftInverse i
  have kill (b : G j) : r (of (M:=G) b) = 1 := by
    dsimp [r]
    rw [lift_of,Pi.mulSingle_eq_of_ne ne]
    rfl
  rintro u _ ⟨a,_,rfl⟩ ⟨b,hb⟩
  have e := congrArg r hb
  rw [kill,map_mul,map_mul,map_inv,left a] at e
  have ea : a = 1 := by
    calc
      a = r u * ((r u)⁻¹ * a * r u) * (r u)⁻¹ := by group
      _ = 1 := by rw [← e]; group
  rw [ea,map_one]

theorem free_on_new_factor {i j : ι} (ne : j ≠ i) (L : Subgroup (G i))
    (x : Monoid.CoprodI G ⧸ factor G j) :
    MulAction.stabilizer (L.map (of : G i →* Monoid.CoprodI G)) x = ⊥ :=
  stabilizer_eq_bot _ _ (separated_factors G ne L) x

end SurfaceConcordance.FreeFactorAction
