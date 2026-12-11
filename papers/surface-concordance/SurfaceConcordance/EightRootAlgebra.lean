import SurfaceConcordance.Labels
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Group.Torsion

/-! The subgroup consequences of Corollary 3.4, and the precise indexing
of the obstruction in the simply connected source case. -/
noncomputable section
namespace SurfaceConcordance
variable {G : Type*} [Group G]

private theorem square_one_of_two {g : G} (h : orderOf g = 2) : g ^ 2 = 1 := by
  rw [← h,pow_orderOf_eq_one]

private theorem ne_one_of_two {g : G} (h : orderOf g = 2) : g ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at h
  exact (by decide : (1 : ℕ) ≠ 2) h

/-- For a normal subgroup the square-root condition detects precisely
the absence of elements of order two in the quotient. -/
theorem squareRootClosed_iff_quotient (H : Subgroup G) [H.Normal] :
    SquareRootClosed H ↔ ∀ y : G ⧸ H, orderOf y ≠ 2 := by
  have mem (a : G) : QuotientGroup.mk' H a = 1 ↔ a ∈ H := QuotientGroup.eq_one_iff _
  constructor
  · intro closed y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H y
    intro h
    exact ne_one_of_two h ((mem a).mpr (closed a ((mem _).mp
      ((map_pow _ a 2).trans (square_one_of_two h)))))
  · intro no a ha
    apply (mem a).mp
    by_contra ne
    exact no _ (orderOf_eq_prime ((map_pow _ a 2).symm.trans ((mem _).mpr ha)) ne)

/-- In particular no normality input has to be supplied for an abelian ambient group. -/
theorem squareRootClosed_iff_abelian {A : Type*} [CommGroup A] (H : Subgroup A) :
    SquareRootClosed H ↔ ∀ y : A ⧸ H, orderOf y ≠ 2 :=
  squareRootClosed_iff_quotient H

/-- The actual double coset indexed by an element of order two. -/
def twoLabel (a : {g : G // orderOf g = 2}) : Coordinate (⊥ : Subgroup G) :=
  ⟨label ⊥ a.val,
   selfDual_of_square_mem _ _ (Subgroup.mem_bot.mpr (square_one_of_two a.property)),
   fun e => ne_one_of_two a.property (Subgroup.mem_bot.mp ((label_identity_iff _ _).mp e))⟩

theorem twoLabel_bijective :
    Function.Bijective (twoLabel (G:=G)) := by
  constructor
  · intro a b h
    obtain ⟨x,hx,y,hy,e⟩ := DoubleCoset.eq.mp (congrArg Subtype.val h)
    apply Subtype.ext
    rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy,one_mul,mul_one] at e
    exact e.symm
  · intro D
    obtain ⟨a,ha,hs⟩ := (selfDual_iff_exists_square_mem _ _).mp D.property.1
    have ne : a ≠ 1 := fun e => D.property.2 (ha.symm.trans (congrArg (label _) e))
    exact ⟨⟨a, orderOf_eq_prime (Subgroup.mem_bot.mp hs) ne⟩,Subtype.ext ha⟩

def twoLabelEquiv : {g : G // orderOf g = 2} ≃ Coordinate (⊥ : Subgroup G) :=
  Equiv.ofBijective twoLabel twoLabel_bijective

@[simp] theorem twoLabelEquiv_apply (a : {g : G // orderOf g = 2}) :
    (twoLabelEquiv a).val = label ⊥ a.val := rfl

theorem squareRootClosed_bot [IsMulTorsionFree G] : SquareRootClosed (⊥ : Subgroup G) := by
  intro a ha
  by_contra h
  have two := orderOf_eq_prime (Subgroup.mem_bot.mp ha) (mt Subgroup.mem_bot.mpr h)
  have le := IsMulTorsionFree.orderOf_le_one a
  rw [two] at le
  exact (by decide : ¬ 2 ≤ 1) le

/-- A choice of the two complementary coordinate directions in ℤ⁴.
The image surface occupies the second two coordinates. -/
abbrev LatticeTwo := Multiplicative (Fin 2 → ℤ)

/-- The quotient attached to a rank-two direct summand in the chosen splitting. -/
def splitQuotient (H : Subgroup G) [H.Normal] (split : G ≃* LatticeTwo × LatticeTwo)
    (image : ∀ a, a ∈ H ↔ (split a).1 = 1) :
    G ⧸ H ≃* LatticeTwo := by
  let p := (MonoidHom.fst LatticeTwo LatticeTwo).comp split.toMonoidHom
  have ker : H = p.ker := by ext a; exact image a
  have onto : Function.Surjective p := by
    intro a
    refine ⟨split.symm (a,1),?_⟩
    change (split (split.symm (a,1))).1 = a
    rw [split.apply_symm_apply]
  exact (QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective p onto)

theorem squareRootClosed_of_latticeQuotient (H : Subgroup G) [H.Normal]
    (e : G ⧸ H ≃* LatticeTwo) : SquareRootClosed H := by
  apply (squareRootClosed_iff_quotient H).mpr
  intro y two
  have h := IsMulTorsionFree.orderOf_le_one (e y)
  rw [e.orderOf_eq,two] at h
  exact (by decide : ¬ 2 ≤ 1) h

/-- A concrete splitting also establishes normality in the given group structure. -/
theorem split_root (H : Subgroup G) (split : G ≃* LatticeTwo × LatticeTwo)
    (image : ∀ a, a ∈ H ↔ (split a).1 = 1) :
    ∃ _ : H.Normal, Nonempty (G ⧸ H ≃* LatticeTwo) ∧ SquareRootClosed H := by
  let p := (MonoidHom.fst LatticeTwo LatticeTwo).comp split.toMonoidHom
  have ker : H = p.ker := by ext a; exact image a
  let _ : H.Normal := ker.symm ▸ (inferInstance : p.ker.Normal)
  let e := splitQuotient H split image
  exact ⟨inferInstance,⟨e⟩,squareRootClosed_of_latticeQuotient H e⟩

/-- Transport through a fundamental group isomorphism, with no commutativity assumption. -/
theorem SquareRootClosed.map_of_bijective {B : Type*} [Group B] {H : Subgroup G}
    (root : SquareRootClosed H) (φ : G →* B) (bij : Function.Bijective φ) :
    SquareRootClosed (H.map φ) := by
  intro b hb
  obtain ⟨a,rfl⟩ := bij.surjective b
  obtain ⟨z,hz,he⟩ := hb
  have e := bij.injective (he.trans (map_pow φ a 2).symm)
  exact ⟨a,root a (e ▸ hz),rfl⟩

end SurfaceConcordance
