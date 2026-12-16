module

public import Brunnian.Algebra.Signed
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# A family of normally generating, non-basis meridians

The word y[y,x] has the same image as y in first homology and in the
quotient killing x. No automorphism of a finite rank free group can
send y to it, even up to conjugacy and inversion. We use only the
finite set of homomorphisms to the symmetric group on three letters.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Nonprimitive
open Set Function

variable {G F : Type} [Group G] [Group F]

/-- An automorphism cannot strictly enlarge the set of representations
in a finite family of all homomorphisms that kill a specified element. -/
theorem equal_tests [Finite (G →* F)] (σ : G ≃* G) (y : G)
    (h : ∀ χ : G →* F, χ y = 1 → χ (σ y) = 1) :
    ∀ χ : G →* F, χ (σ y) = 1 → χ y = 1 := by
  let T := {χ : G →* F // χ y = 1}
  let p (χ : G →* F) := χ.comp σ.toMonoidHom
  have inj : Injective p := by
    intro a b he
    ext g
    obtain ⟨x,rfl⟩ := σ.surjective g
    exact DFunLike.congr_fun he x
  let f (u : T) : T := ⟨p u.val,h u.val u.property⟩
  have fi : Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  intro χ e
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective fi ⟨p χ,e⟩
  have eq : u.val = χ := inj (congrArg Subtype.val hu)
  exact eq ▸ u.property

variable {ι : Type}

def word (i : ι) : FreeGroup (Option ι) :=
  let x := FreeGroup.of (none : Option ι)
  let y := FreeGroup.of (some i)
  y * (y * x * y⁻¹ * x⁻¹)

theorem kill_x (p : FreeGroup (Option ι) →* G) (h : p (FreeGroup.of none) = 1)
    (i : ι) : p (word i) = p (FreeGroup.of (some i)) := by
  simp [word,h]

theorem kill_y (p : FreeGroup (Option ι) →* G) {i : ι} (h : p (FreeGroup.of (some i)) = 1) :
    p (word i) = 1 := by
  simp [word,h]

abbrev Three := Equiv.Perm (Fin 3)

def flip : Three := Equiv.swap 0 1
def rotate : Three := flip * Equiv.swap 1 2

theorem rotate_ne : rotate ≠ 1 := by
  intro h
  have k := DFunLike.congr_fun h (0 : Fin 3)
  exact (by decide : rotate 0 ≠ (1 : Three) 0) k

theorem relation : rotate * (rotate * flip * rotate⁻¹ * flip⁻¹) = 1 := by
  apply Equiv.ext
  decide

def witness (ι : Type) : FreeGroup (Option ι) →* Three :=
  FreeGroup.lift (fun j => j.elim flip (fun _ => rotate))

theorem witness_word (i : ι) : witness ι (word i) = 1 := by
  simp [witness,word,relation]

theorem witness_letter (i : ι) : witness ι (FreeGroup.of (some i)) ≠ 1 := by
  simpa [witness] using rotate_ne

theorem signed_conj_test {a b t : G} (h : Signed a (t * b * t⁻¹)) (f : G →* F)
    (hb : f b = 1) : f a = 1 := by
  rcases h with h|h <;> simp [h,hb]

theorem obstruction [Finite ι] (i : ι)
    (σ : FreeGroup (Option ι) ≃* FreeGroup (Option ι)) (t : FreeGroup (Option ι)) :
    ¬ Signed (σ (FreeGroup.of (some i))) (t * word i * t⁻¹) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : Finite (FreeGroup (Option ι) →* Three) :=
    Finite.of_injective (fun χ : FreeGroup (Option ι) →* Three => χ ∘ FreeGroup.of)
      (fun a b h => FreeGroup.ext_hom a b (congrFun h))
  intro h
  have hk := equal_tests (F := Three) σ (FreeGroup.of (some i))
    (fun χ e => signed_conj_test h χ (kill_y χ e))
  exact witness_letter i (hk (witness ι) (signed_conj_test h _ (witness_word i)))

end Brunnian.Nonprimitive
