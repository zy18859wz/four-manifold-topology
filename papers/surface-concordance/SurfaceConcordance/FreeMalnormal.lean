import SurfaceConcordance.SumPresentation

/-! A permutation proof of malnormality. Over Γ / Π put a free copy of Γ
in each fibre. Make the old factor act trivially on the distinguished
fibre and freely on every other one. The remaining factors act on the
base alone. The coproduct universal property extends these permutations. -/
noncomputable section
namespace SurfaceConcordance
open Monoid.CoprodI
namespace CosetAction
variable {Γ : Type*} [Group Γ] (A : Subgroup Γ)
open scoped Classical
abbrev Space := (Γ ⧸ A) × Γ
def origin : Γ ⧸ A := QuotientGroup.mk (1 : Γ)

theorem stabilizes (a : Γ) : a • origin A = origin A ↔ a ∈ A := by
  change QuotientGroup.mk (a * 1) = (QuotientGroup.mk (1 : Γ) : Γ ⧸ A) ↔ _
  rw [eq_comm,QuotientGroup.eq]
  simp

def act (a : A) (x : Space A) : Space A :=
  (a.val • x.1, if x.1 = origin A then x.2 else a.val * x.2)

theorem act_one (x : Space A) : act A 1 x = x := by simp [act]

theorem act_mul (a b : A) (x : Space A) :
    act A (a * b) x = act A a (act A b x) := by
  have hb : b.val • x.1 = origin A ↔ x.1 = origin A := by
    conv_lhs => rhs; rw [← (stabilizes A b.val).mpr b.property]
    exact (MulAction.injective b.val).eq_iff
  simp only [act,Subgroup.coe_mul,mul_smul,hb]
  split_ifs <;> simp [mul_assoc]

def old : A →* Equiv.Perm (Space A) where
  toFun a := ⟨act A a,act A a⁻¹,fun x => by rw [← act_mul,inv_mul_cancel,act_one],
    fun x => by rw [← act_mul,mul_inv_cancel,act_one]⟩
  map_one' := Equiv.ext (act_one A)
  map_mul' a b := Equiv.ext (act_mul A a b)

def side : Γ →* Equiv.Perm (Space A) where
  toFun a := Equiv.prodCongr (MulAction.toPermHom Γ (Γ ⧸ A) a) (Equiv.refl _)
  map_one' := by ext x <;> simp
  map_mul' a b := by ext x <;> simp [mul_smul]

theorem malnormal {ι : Type*} (G : Option ι → Type*) [∀ i, Group (G i)]
    (e : Monoid.CoprodI G ≃* Γ)
    (eq : ∀ a : Γ, a ∈ A ↔ ∃ y : G none, e (of y) = a)
    (u h : Γ) (hh : h ∈ A) (ne : h ≠ 1) (conj : u⁻¹ * h * u ∈ A) : u ∈ A := by
  let i : G none →* Γ := e.toMonoidHom.comp of
  let j : G none →* A := i.codRestrict A fun a => (eq _).mpr ⟨a,rfl⟩
  let r : ∀ k, G k →* Equiv.Perm (Space A)
    | none => (old A).comp j
    | some _ => (side A).comp (e.toMonoidHom.comp of)
  let L := Monoid.CoprodI.lift r
  let T := L.comp e.symm.toMonoidHom
  have proj (g : Monoid.CoprodI G) (x : Space A) : (L g x).1 = e g • x.1 := by
    induction g using Monoid.CoprodI.induction_on generalizing x with
    | one => simp
    | of k a =>
      dsimp [L]
      rw [lift_of]
      cases k <;> rfl
    | mul a b ha hb => rw [map_mul,Equiv.Perm.mul_apply,ha,hb,map_mul,mul_smul]
  have eval_old {g : Γ} (hg : g ∈ A) (x : Space A) : T g x = act A ⟨g,hg⟩ x := by
    obtain ⟨a,rfl⟩ := (eq _).mp hg
    change Monoid.CoprodI.lift r (e.symm (e (of a))) x = _
    rw [e.symm_apply_apply,lift_of]
    rfl
  let x : Space A := (origin A,1)
  have fixed : T (u⁻¹ * h * u) x = x := by
    rw [eval_old conj]
    simp [x,act,(stabilizes A _).mpr conj]
  have comm : T h (T u x) = T u x := by
    rw [← Equiv.Perm.mul_apply,← map_mul,show h * u = u * (u⁻¹ * h * u) by group,
      map_mul,Equiv.Perm.mul_apply,fixed]
  have base : (T u x).1 = u • origin A := (proj (e.symm u) x).trans
    (by rw [e.apply_symm_apply])
  apply (stabilizes A _).mp
  by_contra bad
  rw [eval_old hh] at comm
  have a := congrArg Prod.snd comm
  change (if (T u x).1 = origin A then _ else h * (T u x).2) = (T u x).2 at a
  rw [ite_eq_right (base ▸ bad : (T u x).1 ≠ origin A)] at a
  exact ne (mul_right_cancel (a.trans (one_mul _).symm))

end CosetAction
namespace Sum
universe u
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old)

include D in
theorem Decomposition.malnormal (u h : FundamentalGroup W w) (hh : h ∈ Old)
    (ne : h ≠ 1) (conj : u⁻¹ * h * u ∈ Old) : u ∈ Old := by
  obtain ⟨e,he⟩ := D.free_product
  apply CosetAction.malnormal Old (groups z p) e _ u h hh ne conj
  intro a
  simp only [he]
  exact iff_of_eq (congrArg (fun A => a ∈ A) D.into_old.symm)

include D in
theorem Decomposition.normalizer_le (H : Subgroup (FundamentalGroup W w))
    (le : H ≤ Old) (nontrivial : H ≠ ⊥) :
    Subgroup.normalizer (H : Set (FundamentalGroup W w)) ≤ Old := by
  obtain ⟨h,hh,ne⟩ := H.bot_or_exists_ne_one.resolve_left nontrivial
  exact fun u hu => D.malnormal u h (le hh) ne
    (le ((Subgroup.mem_normalizer_iff''.mp hu h).mp hh))

end Sum
end SurfaceConcordance
