module

public import Brunnian.Basis.Morse
public import Brunnian.Geometry.Restriction

/-!
# Comparing the two sides of a middle regular level

We use a Morse presentation of a compact orientable 1-handlebody. Either
direction of traversal of the Morse function is allowed. The input about
zero handles is just one elementary cancellation. Repetition, the resulting
genus, and compatibility of the two side identifications are proved below.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Morse
open Set Function

variable {U : Region} {X Y A B C D : Four} {v e g : ℕ}

def Atlas.below (F : Atlas U) : Region := {x ∈ U | F.height x ≤ 2}
def Atlas.above (F : Atlas U) : Region := {x ∈ U | 2 ≤ F.height x}
def Atlas.seam (F : Atlas U) : Region := {x ∈ U | F.height x = 2}

theorem Atlas.union (F : Atlas U) : F.below ∪ F.above = U := by
  ext x
  exact ⟨fun h => h.elim And.left And.left, fun hx =>
    (le_total (F.height x) 2).imp (And.intro hx) (And.intro hx)⟩

theorem Atlas.inter (F : Atlas U) : F.below ∩ F.above = F.seam := by
  ext x
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩, fun h =>
    ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩

/-- Compact, connected, orientable 4-manifold built from `v` zero and `e` one handles.
The Morse charts extend across the regular boundary. For superlevel sets use
the dual index, i.e. indices 4 and 3 of the original function. -/
structure OneBody (A : Four) (v e : ℕ) : Prop where
  compact : A.Compact
  orient : Orientable A.pts
  presentation : ∃ (U : Region) (F : Atlas U), (∀ x ∈ U, F.index x ≠ some 2) ∧
    bd4 A.pts = F.seam ∧
    ((A.pts = F.below ∧ F.Count 0 v ∧ F.Count 1 e) ∨
     (A.pts = F.above ∧ F.Count 4 v ∧ F.Count 3 e))

/-- Two compact pieces in a closed manifold, meeting along their whole common boundary. -/
structure Split (X A B : Four) : Prop where
  closed : X.Closed
  compact₁ : A.Compact
  compact₂ : B.Compact
  cover : A.pts ∪ B.pts = X.pts
  overlap : A.pts ∩ B.pts = bd4 A.pts
  common : bd4 A.pts = bd4 B.pts

def BoundaryExtends (R : Region) : Prop :=
  ∀ u : V → V, IsDiff u (bd4 R) (bd4 R) →
    ∃ f : V → V, IsDiff f R R ∧ EqOn f u (bd4 R)

/-- Standard regular-level and handle calculus. Connectedness in `regular` follows
from the Morse handle theorem, since the remaining attachments in either
direction all have connected attaching regions. The last two clauses are
Laudenbach–Poénaru (Cerf for the ball) and smooth collar uniqueness. -/
structure CutInputs : Prop where
  regular : ∀ {X : Four}, X.Closed → Orientable X.pts → ∀ F : Atlas X.pts,
    (∀ x ∈ X.pts, F.index x ≠ some 2) →
    (∃ A : Four, A.pts = F.below ∧ A.Compact ∧ Orientable A.pts ∧ bd4 A.pts = F.seam) ∧
    (∃ B : Four, B.pts = F.above ∧ B.Compact ∧ Orientable B.pts ∧ bd4 B.pts = F.seam)
  cancel : ∀ {A : Four} {v e : ℕ}, OneBody A (v+2) e →
    ∃ k, e = k+1 ∧ OneBody A (v+1) k
  classify : ∀ {A B : Four} {g : ℕ}, OneBody A 1 g → OneBody B 1 g →
    Diffeomorphic A.pts B.pts
  extend : ∀ {A : Four} {g : ℕ}, OneBody A 1 g → BoundaryExtends A.pts
  glue : ∀ {X Y A B C D : Four}, Split X A B → Split Y C D →
    ∀ {f g : V → V}, IsDiff f A.pts C.pts → IsDiff g B.pts D.pts →
    EqOn f g (bd4 A.pts) → Diffeomorphic X.pts Y.pts

/-- Merge all zero handles with the one handles that join distinct components. -/
theorem reduce (h : OneBody A (v+1) e) (H : CutInputs) :
    v ≤ e ∧ OneBody A 1 (e-v) := by
  induction v generalizing e with
  | zero => exact ⟨Nat.zero_le _, by simpa using h⟩
  | succ v ih =>
    obtain ⟨k, rfl, hk⟩ := H.cancel h
    obtain ⟨hle, hbody⟩ := ih hk
    exact ⟨Nat.succ_le_succ hle, by rwa [Nat.succ_sub_succ]⟩

theorem reduce_pos (H : CutInputs) (h : OneBody A v e) (hv : 0 < v) :
    v ≤ e + 1 ∧ OneBody A 1 (1 + e - v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  obtain ⟨hle, hb⟩ := reduce h H
  exact ⟨Nat.succ_le_succ hle, by rwa [Nat.add_comm 1, Nat.succ_sub_succ]⟩

/-- Correct the discrepancy of the two gluing maps by a boundary extension
on the second piece. The collar theorem is used only after pointwise agreement. -/
theorem compare_split (H : CutInputs) (s : Split X A B) (t : Split Y C D)
    (hAC : Diffeomorphic A.pts C.pts) (hBD : Diffeomorphic B.pts D.pts)
    (hB : BoundaryExtends B.pts) : Diffeomorphic X.pts Y.pts := by
  obtain ⟨f, hf⟩ := hAC
  obtain ⟨g, hg⟩ := hBD
  obtain ⟨k, hk, _, hgk⟩ := hg.inverse_exists
  have hf' : IsDiff f (bd4 B.pts) (bd4 D.pts) := by
    rw [← s.common, ← t.common]
    exact hf.on_edge 4
  obtain ⟨u, hu, he⟩ := hB (k ∘ f) ((hk.on_edge 4).comp hf')
  refine H.glue s t hf (hg.comp hu) ?_
  rw [s.common]
  intro x hx
  exact ((congrArg g (he hx)).trans (hgk (edge_subset (hf'.maps hx)))).symm

/-- Splitting a closed manifold with symmetric counts and no index 2. -/
theorem split_at_two (H : CutInputs) (hc : X.Closed) (ho : Orientable X.pts)
    {F : Atlas X.pts} (h : F.Counts v e e v) :
    ∃ A B : Four, Split X A B ∧ OneBody A v e ∧ OneBody B v e := by
  obtain ⟨⟨A, ha, hac, hao, hab⟩, ⟨B, hb, hbc, hbo, hbb⟩⟩ := H.regular hc ho F h.noMiddle
  refine ⟨A, B, ⟨hc, hac, hbc, ?_, ?_, hab.trans hbb.symm⟩,
    ⟨hac, hao, _, F, h.noMiddle, hab, Or.inl ⟨ha, h.bottom, h.lower⟩⟩,
    ⟨hbc, hbo, _, F, h.noMiddle, hbb, Or.inr ⟨hb, h.top, h.upper⟩⟩⟩
  · rw [ha, hb, F.union]
  · rw [hab, ha, hb, F.inter]

/-- In dimension four, the two no-middle decompositions have the same
diffeomorphism type when their reduced genera agree. -/
theorem compare (H : CutInputs) (hc : X.Closed) (ho : Orientable X.pts)
    (hc' : Y.Closed) (ho' : Orientable Y.pts) {F : Atlas X.pts} {F' : Atlas Y.pts}
    (h : F.Counts v e e v) (h' : F'.Counts 1 (1 + e - v) (1 + e - v) 1)
    (hv : 0 < v) : v ≤ e + 1 ∧ Diffeomorphic X.pts Y.pts := by
  obtain ⟨A, B, s, ha, hb⟩ := split_at_two H hc ho h
  obtain ⟨C, D, t, hc, hd⟩ := split_at_two H hc' ho' h'
  obtain ⟨hle, ha'⟩ := reduce_pos H ha hv
  obtain ⟨_, hb'⟩ := reduce_pos H hb hv
  exact ⟨hle, compare_split H s t (H.classify ha' hc) (H.classify hb' hd) (H.extend hb')⟩

end Brunnian.Morse
