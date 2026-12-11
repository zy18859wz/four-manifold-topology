import SurfaceConcordance.FreeFactorAction
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! For H ∩ uKu⁻¹ trivial, the direct sum over H\\Γ/K of the regular modules
with coefficients B represents the balanced maps Γ × B → V. This is proved
for arbitrary representations including nontrivial K-action on B. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction
open Finsupp

variable {Γ : Type*} [Group Γ] (H K : Subgroup Γ)
    {R B V : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]

abbrev Copies (B : Type*) [AddCommGroup B] := Reps H K →₀ H →₀ B

/-- H shifts only the H index. There is no action on the coefficients B. -/
def shift (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] :
    Representation R H (H →₀ B) where
  toFun a := lmapDomain B R (a * ·)
  map_one' := by
    apply lhom_ext
    intro h b
    simp
  map_mul' a b := by
    apply lhom_ext
    intro h x
    simp [mul_assoc]

theorem shift_single (a h : H) (b : B) :
    shift H R B a (single h b) = single (a * h) b := by
  change (lmapDomain B R (a * ·)) (single h b) = _
  simp

abbrev regularCopies (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] :
    Representation R H (Copies H K B) := (shift H R B).finsupp (Reps H K)

theorem regularCopies_single (d : Reps H K) (a h : H) (b : B) :
    regularCopies H K R B a (single d (single h b)) = single d (single (a*h) b) := by
  rw [regularCopies,Representation.finsupp_single,shift_single]

variable (sep : Separated H K) (ρ : Representation R K B)

/-- The normal form of x ⊗ b is supported on (d,h) with coefficient k b
when x = h d.out k. -/
def normalForm (x : Γ) : B →ₗ[R] Copies H K B :=
  let t := (decomposition H K sep).symm x
  (lsingle t.1) ∘ₗ (lsingle t.2.1) ∘ₗ (ρ t.2.2)

theorem normalForm_expand (d : Reps H K) (h : H) (k : K) (b : B) :
    normalForm H K sep ρ (decomposition H K sep (d,h,k)) b =
      single d (single h (ρ k b)) := by
  simp [normalForm]

theorem normalForm_basic (d : Reps H K) (h : H) (b : B) :
    normalForm H K sep ρ ((h:Γ) * d.out) b = single d (single h b) := by
  have e : decomposition H K sep (d,h,1) = (h:Γ) * d.out := mul_one _
  rw [← e,normalForm_expand]
  simp

theorem normalForm_balanced (x : Γ) (k : K) (b : B) :
    normalForm H K sep ρ (x * k) b = normalForm H K sep ρ x (ρ k b) := by
  obtain ⟨⟨d,h,c⟩,rfl⟩ := (decomposition H K sep).surjective x
  rw [← decomposition_right,normalForm_expand,normalForm_expand,map_mul]
  rfl

theorem normalForm_equivariant (x : Γ) (a : H) (b : B) :
    normalForm H K sep ρ ((a:Γ) * x) b =
      regularCopies H K R B a (normalForm H K sep ρ x b) := by
  obtain ⟨⟨d,h,c⟩,rfl⟩ := (decomposition H K sep).surjective x
  rw [← decomposition_left,normalForm_expand,normalForm_expand,regularCopies_single]

variable (q : Γ → B →ₗ[R] V)

def fromCopies : Copies H K B →ₗ[R] V :=
  lsum R fun d => lsum R fun h => q ((h:Γ) * d.out)

theorem fromCopies_single (d : Reps H K) (h : H) (b : B) :
    fromCopies H K q (single d (single h b)) = q ((h:Γ) * d.out) b := by
  rw [fromCopies,lsum_single,lsum_single]

theorem fromCopies_normalForm
    (bal : ∀ (x : Γ) (k : K) (b : B), q (x * k) b = q x (ρ k b))
    (x : Γ) (b : B) : fromCopies H K q (normalForm H K sep ρ x b) = q x b := by
  obtain ⟨⟨d,h,c⟩,rfl⟩ := (decomposition H K sep).surjective x
  rw [normalForm_expand,fromCopies_single]
  exact (bal ((h:Γ) * d.out) c b).symm

theorem on_copies_ext {L M : Copies H K B →ₗ[R] V}
    (h : ∀ (d : Reps H K) (a : H) (b : B), L (single d (single a b)) = M (single d (single a b))) :
    L = M :=
  lhom_ext' (fun d => lhom_ext (fun a b => h d a b))

theorem balanced_universal
    (bal : ∀ (x : Γ) (k : K) (b : B), q (x * k) b = q x (ρ k b)) :
    ∃! L : Copies H K B →ₗ[R] V, ∀ x b, L (normalForm H K sep ρ x b) = q x b := by
  refine ⟨fromCopies H K q,fromCopies_normalForm H K sep ρ q bal,?_⟩
  intro L hL
  apply on_copies_ext
  intro d a b
  rw [fromCopies_single,← normalForm_basic H K sep ρ d a b,hL]

end SurfaceConcordance.FreeFactorAction
