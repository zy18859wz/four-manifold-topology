module

public import Brunnian.Marked.Permutation

/-! # The binary specialization and the two specified holes in Section 2 -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function

def binary : Layout Bool where
  chart i := if i then positive else negative
  disjoint := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact separate
    · exact separate.symm
    · exact (h rfl).elim

theorem binary_left : binary.holes false = leftHole := negative_tube
theorem binary_right : binary.holes true = rightHole := positive_tube

theorem union_bool (S : Bool → Region) : (⋃ i, S i) = S false ∪ S true := by
  ext x
  simp only [mem_iUnion,Bool.exists_bool,mem_union]

theorem binary_shell : shellSet binary.holes = pairShell := by
  rw [shellSet,drill,union_bool,binary_left,binary_right]
  rfl

def pair (A B : Entry) (i : Bool) := if i then B else A

variable {A B : Entry} {X : Four}

def asDiagram (d : PairDiagram A.piece B.piece A.mark B.mark X) :
    Diagram (pair A B) binary.holes X where
  holes := binary.tubes
  shell := d.shell
  put i := if i then d.second else d.first
  shellEmb := by rw [binary_shell]; exact d.shellEmb
  putEmb := by
    rintro (_|_)
    · exact d.firstEmb
    exact d.secondEmb
  outer := d.outer
  disjoint := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact d.disjoint
    · exact d.disjoint.symm
    exact (h rfl).elim
  free := by
    rw [binary_shell]
    rintro (_|_)
    · exact d.leftFree
    exact d.rightFree
  join := by
    rintro (_|_)
    · rw [binary_left]
      exact d.leftSeam
    rw [binary_right]
    exact d.rightSeam
  cover := by
    rw [binary_shell,union_bool,← union_assoc]
    exact d.cover

def asPair (d : Diagram (pair A B) binary.holes X) :
    PairDiagram A.piece B.piece A.mark B.mark X where
  leftMark := A.marking
  rightMark := B.marking
  shell := d.shell
  first := d.put false
  second := d.put true
  shellEmb := by rw [← binary_shell]; exact d.shellEmb
  firstEmb := d.putEmb false
  secondEmb := d.putEmb true
  outer := d.outer
  disjoint := d.disjoint (show false ≠ true by decide)
  leftFree := by rw [← binary_shell]; exact d.free false
  rightFree := by rw [← binary_shell]; exact d.free true
  leftSeam := by rw [← binary_left]; exact d.join false
  rightSeam := by rw [← binary_right]; exact d.join true
  cover := by
    rw [← binary_shell,union_assoc,← d.cover]
    rw [union_bool]
    rfl

theorem binary_iff :
    PairProduct A.piece B.piece A.mark B.mark X ↔ Nonempty (Diagram (pair A B) binary.holes X) :=
  ⟨fun ⟨d⟩ => ⟨asDiagram d⟩,fun ⟨d⟩ => ⟨asPair d⟩⟩

theorem exchange (b : SupportedBoundaryGerm) (motion : OrderedBalls)
    (d : PairDiagram A.piece B.piece A.mark B.mark X)
    {Y : Four} (t : PairDiagram B.piece A.piece B.mark A.mark Y) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) t.shell seam ∧
      EqOn (r ∘ d.first) t.second A.piece.pts ∧ EqOn (r ∘ d.second) t.first B.piece.pts := by
  let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  obtain ⟨r,hr,outer,f⟩ := permutation b motion
    (asDiagram (A := A) (B := B) d) (asDiagram (A := B) (B := A) t) e
    (fun i => by cases i <;> rfl)
  exact ⟨r,hr,outer,f false,f true⟩

end Brunnian.Marked
