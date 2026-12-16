module

public import Brunnian.Marked.Binary
public import Brunnian.Marked.Single

/-! # Associativity of the binary marked operation -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function

/-- The three labels in the two parenthesizations. The two members of
the expanded slot have labels false and true, in that order. -/
def reassociate : (Bool ⊕ Others false) ≃ (Bool ⊕ Others true) where
  toFun
    | .inl false => .inr ⟨false,by decide⟩
    | .inl true => .inl false
    | .inr _ => .inl true
  invFun
    | .inl false => .inl true
    | .inl true => .inr ⟨true,by decide⟩
    | .inr _ => .inl false
  left_inv := by
    rintro ((_|_) | ⟨(_|_),h⟩)
    · rfl
    · rfl
    · exact (h rfl).elim
    rfl
  right_inv := by
    rintro ((_|_) | ⟨(_|_),h⟩)
    · rfl
    · rfl
    · rfl
    exact (h rfl).elim

/-- The two bracketings of three arbitrary marked pieces give
diffeomorphic manifolds. The comparison fixes the natural boundary
coordinates pointwise and each original copy is exactly parametrized.
Intermediate products use their canonical markings. -/
theorem associative (b : SupportedBoundaryGerm) (motion : OrderedBalls)
    (A B C : Entry) {U W X Y : Four}
    (ab : PairDiagram A.piece B.piece A.mark B.mark U)
    (bc : PairDiagram B.piece C.piece B.mark C.mark W)
    (l : PairDiagram U C.piece (asDiagram (A := A) (B := B) ab).entry.mark C.mark X)
    (r : PairDiagram A.piece W A.mark (asDiagram (A := B) (B := C) bc).entry.mark Y) :
    ∃ f, IsDiff f X.pts Y.pts ∧ EqOn (f ∘ l.shell) r.shell seam ∧
      EqOn (f ∘ l.first ∘ ab.first) r.first A.piece.pts ∧
      EqOn (f ∘ l.first ∘ ab.second) (r.second ∘ bc.first) B.piece.pts ∧
      EqOn (f ∘ l.second) (r.second ∘ bc.second) C.piece.pts := by
  let p := asDiagram (A := A) (B := B) ab
  let q := asDiagram (A := B) (B := C) bc
  let d := asDiagram (A := p.entry) (B := C) l
  let t := asDiagram (A := A) (B := q.entry) r
  obtain ⟨l',el,ol⟩ := d.substitute_one (i := false) p b p.mark_shell
  obtain ⟨r',er,or'⟩ := t.substitute_one (i := true) q b q.mark_shell
  have eq (z : Bool ⊕ Others false) :
      splice (pair A q.entry) true (pair B C) (reassociate z) =
      splice (pair p.entry C) false (pair A B) z := by
    rcases z with (_|_) | ⟨(_|_),h⟩
    · rfl
    · rfl
    · exact (h rfl).elim
    rfl
  obtain ⟨f,hf,outer,e⟩ := permutation b motion l' r' reassociate eq
  rw [el,er] at e
  exact ⟨f,hf,fun _ h => (congrArg f (ol (outer_in binary.tubes h)).symm).trans
    ((outer h).trans (or' (outer_in binary.tubes h))),e (.inl false),e (.inl true),
    e (.inr ⟨true,by decide⟩)⟩

end Brunnian.Marked
