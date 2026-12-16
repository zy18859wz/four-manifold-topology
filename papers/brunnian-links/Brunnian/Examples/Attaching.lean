module

public import Brunnian.Examples.Cancellation

/-!
# Realizing the modified words by actual framed circles

We embed two families simultaneously. One is a complete basis and is
only used to analyze surgery on its first component. The other consists
of that first component together with the modified words.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

namespace Nonprimitive
open Stages

variable {ι : Type} [Finite ι] {X : Four}

def listWords (j : Option (ι ⊕ ι)) : FreeGroup (Option ι) :=
  j.elim (FreeGroup.of none) (Sum.elim (fun i => FreeGroup.of (some i)) word)

theorem realize (P : RealizeCircles) (o : Orientable X.pts)
    (B : FreeGroup (Option ι) ≃* X.π) :
    ∃ a w u, Tubes handle X.pts (add a w) ∧
      (∀ j, Represents X (add a w j) (B (FreeGroup.of j))) ∧
      Tubes handle X.pts (add a u) ∧ (∀ i, Represents X (u i) (B (word i))) := by
  obtain ⟨r,t,h⟩ := P X o (fun j : Option (ι ⊕ ι) => B (listWords j))
  let a := r none
  let w (i : ι) := r (some (.inl i))
  let u (i : ι) := r (some (.inr i))
  have left : Tubes handle X.pts w :=
    t.reindex (a := fun i => some (Sum.inl i)) (fun i j e => by simpa using e)
  have right : Tubes handle X.pts u :=
    t.reindex (a := fun i => some (Sum.inr i)) (fun i j e => by simpa using e)
  refine ⟨a,w,u,tubes (t.emb none) left ?_,?_,tubes (t.emb none) right ?_,
    fun i => h (some (.inr i))⟩
  · exact fun i => t.disjoint (show none ≠ some (Sum.inl i : ι ⊕ ι) by simp)
  · rintro (_|i)
    · exact h none
    · exact h (some (.inl i))
  · exact fun i => t.disjoint (show none ≠ some (Sum.inr i : ι ⊕ ι) by simp)

theorem attaching (H : BasisInputs) (P : RealizeCircles) (o : Orientable X.pts)
    (hX : IsJ (Nat.card (Option ι)) X) :
    ∃ (B : FreeGroup (Option ι) ≃* X.π) (t v : Option ι → V → V) (q : V → V),
      CircleSurgery X.pts (sphere 4) t v q ∧
      Represents X (t none) (B (FreeGroup.of none)) ∧
      ∀ i : ι, Represents X (t (some i)) (B (word i)) := by
  obtain ⟨S⟩ := H.gluing.round
  have j : WithHandles (Nat.card (Option ι)) S.S.pts X.pts := S.pts.symm ▸ hX.2
  obtain ⟨F⟩ := Basis.construct H.position S.sc hX.1 j (ι := Option ι) rfl
  obtain ⟨a,w,u,t,r,s,h⟩ := realize P o F.b
  obtain ⟨v,q,z⟩ := cancel H hX F.b t r s h
  exact ⟨F.b,add a u,v,q,z,r none,h⟩

end Nonprimitive
end Brunnian
