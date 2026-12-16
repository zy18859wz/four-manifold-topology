module

public import Brunnian.Links.One
public import Brunnian.Geometry.SphereTopology
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases

/-!
# Chosen meridians can fail to generate

In any free meridional basis with at least two elements, change a
single whisker. Two homomorphisms to the symmetric group of three
letters then agree on all the resulting meridians but differ on the
original ones. The new family still normally generates. The example
already occurs in every unlink with at least two components.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem Meridian.change_basing {M : Four} {u : V → V} {x : M.π}
    (h : Meridian M u x) (g : M.π) : Meridian M u (g * x * g⁻¹) := by
  obtain ⟨A,i,e,hA,hi,rfl⟩ := h
  exact ⟨A,⟨i.f,_,i.emb,i.induced.conj g⟩,e,hA,hi,rfl⟩

namespace BadBasings

def a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def b : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem separated : b ≠ a := by
  intro h
  have : b 2 = a 2 := DFunLike.congr_fun h 2
  exact (by decide : b 2 ≠ a 2) this

theorem coincide : b * a * b * (b * a)⁻¹ = a := by
  ext z
  fin_cases z <;> decide

variable {ι : Type} {M : Four} {u : ι → V → V}

theorem bad_choice (i j : ι) (hne : i ≠ j) (m : FreeGroup ι ≃* M.π)
    (h : MeridianBasis M u m) :
    ∃ x : ι → M.π, (∀ k, Meridian M (u k) (x k)) ∧
      (∀ k, k ≠ j → x k = m (FreeGroup.of k)) ∧
      ¬ Surjective (FreeGroup.lift x) := by
  classical
  let y := fun k => m (FreeGroup.of k)
  let g := y j * y i
  let x := fun k => if k = j then g * y j * g⁻¹ else y k
  let A := FreeGroup.lift (fun _ : ι => a) |>.comp m.symm.toMonoidHom
  let B := FreeGroup.lift (fun k : ι => if k = j then b else a) |>.comp m.symm.toMonoidHom
  have ha (k : ι) : A (y k) = a := by simp [A,y]
  have hb (k : ι) : B (y k) = if k = j then b else a := by simp [B,y]
  refine ⟨x,?_,fun k hk => ite_eq_right hk,?_⟩
  · intro k
    by_cases e : k = j
    · subst k
      rw [show x j = g * y j * g⁻¹ from ite_eq_left rfl]
      exact (h j).change_basing g
    rw [show x k = y k from ite_eq_right e]
    exact h k
  · have agree : A.comp (FreeGroup.lift x) = B.comp (FreeGroup.lift x) := by
      apply FreeGroup.ext_hom
      intro k
      by_cases e : k = j
      · subst k
        simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,x,↓reduceIte,
          g,map_mul,map_inv,ha,hb,hne]
        rw [coincide]
        group
      simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,x,ite_eq_right e,ha,hb]
    intro hs
    obtain ⟨z,hz⟩ := hs (y j)
    have t : A (FreeGroup.lift x z) = B (FreeGroup.lift x z) := DFunLike.congr_fun agree z
    rw [hz,ha,hb,ite_eq_left rfl] at t
    exact separated t.symm

end BadBasings

theorem LinkData.bad_basings {ι : Type} [Finite ι] (D : LinkData ι)
    (p : ExcisionInputs) (h : D.HasBasis) (i j : ι) (hne : i ≠ j) :
    IsFreeGroup D.X.π ∧ ∃ x : ι → D.X.π, (∀ k, Meridian D.X (D.u k) (x k)) ∧
      Subgroup.normalClosure (range x) = ⊤ ∧ ¬ Surjective (FreeGroup.lift x) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨x,hx,_,hn⟩ := BadBasings.bad_choice i j hne m hm
  exact ⟨IsFreeGroup.ofMulEquiv m,x,hx,D.normal_generation p
    (standard_caps SphereTopology.sphere_two) SphereTopology.sphere_four hx,hn⟩

theorem unlink_bad_basings (r : RecognitionInputs) (p : ExcisionInputs)
    (n : ℕ) (h : 2 ≤ n) :
    ∃ D : LinkData (Fin n), Spanned D.L (sphere 4) ∧ IsFreeGroup D.X.π ∧
      ∃ x : Fin n → D.X.π, (∀ k, Meridian D.X (D.u k) (x k)) ∧
        Subgroup.normalClosure (range x) = ⊤ ∧ ¬ Surjective (FreeGroup.lift x) := by
  obtain ⟨D,un,_,b⟩ := standard_link r.basis r.morse r.link r.std (Fin n)
  exact ⟨D,un,D.bad_basings p b ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)⟩

end Brunnian
