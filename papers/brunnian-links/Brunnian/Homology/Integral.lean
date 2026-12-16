module

public import Brunnian.Cyclic.Invariance
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Integral singular homology

This module uses Mathlib's singular simplicial set and chain complex.
The comparison is the classical degree-one Hurewicz theorem, including
naturality, on path-connected spaces. Its application to the cyclic
invariant is proved separately from the abelianized calculation.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open CategoryTheory AlgebraicTopology Set Function Multiplicative

/-- Integer coefficients, in the category of abelian groups. -/
def homologyOne : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)

abbrev Body.H₁ {n : ℕ} (X : Body n) : Type :=
  (homologyOne.obj (TopCat.of X.pts)).carrier

variable {a b : ℕ} {X : Body a} {Y : Body b}

def integralMap (f : C(X.pts,Y.pts)) : X.H₁ →+ Y.H₁ :=
  (homologyOne.map (TopCat.ofHom f)).hom

def Emb.integral (j : Emb X Y) : X.H₁ →+ Y.H₁ := integralMap j.emb.map

/-- Degree-one Hurewicz isomorphism and its naturality. No smooth structure,
choices of bases, or distinguished elements enter the comparison law. -/
structure FirstHurewicz where
  iso : ∀ {n : ℕ} (A : Body n), Group.Abelianization A.π ≃* Multiplicative A.H₁
  natural : ∀ {a b : ℕ} {X : Body a} {Y : Body b} (f : C(X.pts,Y.pts)) (p : X.π →* Y.π),
    Realizes X Y (FundamentalGroupoid.map f) p →
      ∀ x, integralMap f (iso X x).toAdd = (iso Y (Group.Abelianization.map p x)).toAdd

theorem FirstHurewicz.map (H : FirstHurewicz) (j : Emb X Y) (x : Group.Abelianization X.π) :
    j.integral (H.iso X x).toAdd = (H.iso Y (Group.Abelianization.map j.π x)).toAdd := by
  obtain ⟨F,e,r⟩ := j.induced
  have h : F = j.emb.map := ContinuousMap.ext fun z => Subtype.ext (e z)
  subst F
  exact H.natural _ _ r x

namespace Integral
variable {M N : Four} {d : ℕ} {v : M.H₁}

def signed {A : Type} [AddGroup A] (v : A) : Set A := {v,-v}

def Primitive {A : Type} [AddGroup A] (v : A) : Prop :=
  ∃ ℓ : A →+ ℤ, ℓ v = 1

/-- The set of pairs in integral singular homology, in additive notation. -/
def cyclic (H : FirstHurewicz) (M : Four) : Set (Set M.H₁ × ℕ) :=
  {z | ∃ v : M.H₁, z.1 = signed v ∧ Detects M ((H.iso M).symm (ofAdd v)) z.2}

theorem signed_eq_iff {A : Type} [AddGroup A] {x y : A} :
    signed x = signed y ↔ Signed (ofAdd x) (ofAdd y) := by
  constructor
  · intro h
    have h' : x ∈ signed y := h ▸ (show x ∈ signed x by simp [signed])
    change x = y ∨ x = -y
    simpa [signed] using h'
  · intro h
    change x = y ∨ x = -y at h
    rcases h with rfl | rfl
    · rfl
    · simp [signed,Set.pair_comm]

variable (H : FirstHurewicz)

@[simp] theorem mem_cyclic : (signed v,d) ∈ cyclic H M ↔
    Detects M ((H.iso M).symm (ofAdd v)) d := by
  constructor
  · rintro ⟨w,he,h⟩
    exact h.congr ((signed_eq_iff.mp he).map (H.iso M).symm)
  · exact fun h => ⟨v,rfl,h⟩

theorem primitive (h : (signed v,d) ∈ cyclic H M) : Primitive v := by
  obtain ⟨l,hl⟩ := ((mem_cyclic H).mp h).primitive
  let p := l.comp (H.iso M).symm.toMonoidHom
  let f : M.H₁ →+ ℤ := AddMonoidHom.toMultiplicative.symm p
  change f v = 1 ∨ f v = -1 at hl
  rcases hl with ha|ha
  · exact ⟨f,ha⟩
  · exact ⟨-f,by simp [ha]⟩

theorem invariant (j : Emb M N) (hj : IsDiff j.f M.pts N.pts) :
    (signed v,d) ∈ cyclic H M ↔ (signed (j.integral v),d) ∈ cyclic H N := by
  rw [mem_cyclic,mem_cyclic,detects_diffeomorphism j hj]
  have h := H.map j ((H.iso M).symm (ofAdd v))
  rw [MulEquiv.apply_symm_apply] at h
  rw [show j.integral v = (H.iso N (j.hOne ((H.iso M).symm (ofAdd v)))).toAdd from h]
  rw [ofAdd_toAdd,MulEquiv.symm_apply_apply]

end Integral
end Brunnian
