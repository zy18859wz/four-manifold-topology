import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Path

/-! Four embedded intervals joined cyclically determine an embedded circle
when the adjacent edges meet at their designated ends and opposite edges
are disjoint. Evaluation retains the indicated order of traversal. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.FourEdgeCircle
variable {X : Type} [TopologicalSpace X] {x y z w : X}

theorem join {f : Path x y} {h : Path y z} (fi : Injective f) (hi : Injective h)
    (meet : ∀ t u, f t=h u → t=1 ∧ u=0) : Injective (f.trans h) := by
  intro t u same
  simp only [Path.trans_apply] at same
  split_ifs at same with ht hu hu
  · have e:=congrArg Subtype.val (fi same); exact Subtype.ext (by dsimp only at e; linarith)
  · obtain ⟨e,j⟩:=meet _ _ same
    have et:=congrArg Subtype.val e; have eu:=congrArg Subtype.val j
    change 2*t.val=1 at et; change 2*u.val-1=0 at eu
    exact Subtype.ext (by linarith)
  · obtain ⟨e,j⟩:=meet _ _ same.symm
    have et:=congrArg Subtype.val j; have eu:=congrArg Subtype.val e
    change 2*t.val-1=0 at et; change 2*u.val=1 at eu
    exact Subtype.ext (by linarith)
  · have e:=congrArg Subtype.val (hi same); exact Subtype.ext (by dsimp only at e; linarith)

private theorem halfopen (f h : Path x y) (fi : Injective f) (hi : Injective h)
    (meet : ∀ t u, f t=h u → (t=0 ∧ u=0) ∨ (t=1 ∧ u=1)) {t u : unitInterval}
    (tl : t<1) (ul : u<1) (same : f.trans h.symm t=f.trans h.symm u) : t=u := by
  simp only [Path.trans_apply] at same
  split_ifs at same with ht hu hu
  · have e:=congrArg Subtype.val (fi same); exact Subtype.ext (by dsimp only at e; linarith)
  · rcases meet _ _ same with ⟨_,j⟩|⟨e,j⟩
    · have eu:=congrArg Subtype.val j; change 1-(2*u.val-1)=0 at eu
      exact False.elim ((show u.val<1 from ul).ne (by linarith))
    · have et:=congrArg Subtype.val e; have eu:=congrArg Subtype.val j
      change 2*t.val=1 at et; change 1-(2*u.val-1)=1 at eu
      exact Subtype.ext (by linarith)
  · rcases meet _ _ same.symm with ⟨_,j⟩|⟨e,j⟩
    · have et:=congrArg Subtype.val j; change 1-(2*t.val-1)=0 at et
      exact False.elim ((show t.val<1 from tl).ne (by linarith))
    · have eu:=congrArg Subtype.val e; have et:=congrArg Subtype.val j
      change 2*u.val=1 at eu; change 1-(2*t.val-1)=1 at et
      exact Subtype.ext (by linarith)
  · have e:=congrArg Subtype.val (hi same)
    change 1-(2*t.val-1)=1-(2*u.val-1) at e
    exact Subtype.ext (by linarith)

def turn (f : Path x x) : C(AddCircle (1:ℝ),X) :=
  ⟨AddCircle.liftIco 1 0 f.extend,AddCircle.liftIco_zero_continuous (f.extend_zero.trans f.extend_one.symm) f.continuous_extend.continuousOn⟩

theorem turn_at (f : Path x x) (t : unitInterval) : turn f (t.val : AddCircle (1:ℝ))=f t := by
  by_cases e : t=1
  · subst t; change AddCircle.liftIco (1:ℝ) 0 f.extend ((1:ℝ):AddCircle (1:ℝ))=_
    rw [AddCircle.coe_period,←AddCircle.coe_zero (p:=(1:ℝ)),AddCircle.liftIco_zero_coe_apply (by norm_num),f.extend_zero,Path.target]
  · change AddCircle.liftIco (1:ℝ) 0 f.extend (t.val : AddCircle (1:ℝ))=_
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1,lt_of_le_of_ne t.2.2 (fun h => e (Subtype.ext h))⟩,Path.extend_apply]

theorem simple [T2Space X] (f h : Path x y) (fi : Injective f) (hi : Injective h)
    (meet : ∀ t u,f t=h u → (t=0 ∧ u=0) ∨ (t=1 ∧ u=1)) : IsEmbedding (turn (f.trans h.symm)) := by
  refine ((turn (f.trans h.symm)).continuous.isClosedEmbedding ?_).isEmbedding
  intro a b eqn
  let q (z : AddCircle (1:ℝ)):=AddCircle.equivIco (1:ℝ) 0 z
  let t (z : AddCircle (1:ℝ)) : unitInterval:=⟨(q z).val,(q z).property.1,by simpa [q] using (q z).property.2.le⟩
  have cast (z : AddCircle (1:ℝ)) : ((t z).val : AddCircle (1:ℝ))=z := AddCircle.coe_equivIco
  have less (z : AddCircle (1:ℝ)) : t z<1 := by change (q z).val<1; simpa using (q z).property.2
  rw [←cast a,←cast b,turn_at,turn_at] at eqn
  exact (cast a).symm.trans ((congrArg (fun i : unitInterval => (i.val : AddCircle (1:ℝ))) (halfopen f h fi hi meet (less a) (less b) eqn)).trans (cast b))

/-- Upper arc, second fiber, reversed lower arc, and first fiber.
The second pair of edges is parametrized from the same initial point. -/
theorem four [T2Space X] (A : Path x y) (B : Path y z) (C : Path x w) (D : Path w z)
    (a : Injective A) (b : Injective B) (c : Injective C) (d : Injective D)
    (ab : ∀ t u,A t=B u → t=1 ∧ u=0) (cd : ∀ t u,C t=D u → t=1 ∧ u=0)
    (ac : ∀ t u,A t=C u → t=0 ∧ u=0) (bd : ∀ t u,B t=D u → t=1 ∧ u=1)
    (ad : ∀ t u,A t≠D u) (bc : ∀ t u,B t≠C u) :
    IsEmbedding (turn ((A.trans B).trans (C.trans D).symm)) := by
  apply simple _ _ (join a b ab) (join c d cd)
  intro t u e
  simp only [Path.trans_apply] at e
  split_ifs at e with ht hu hu
  · obtain ⟨e,j⟩:=ac _ _ e
    have et:=congrArg Subtype.val e; have eu:=congrArg Subtype.val j
    change 2*t.val=0 at et; change 2*u.val=0 at eu
    exact Or.inl ⟨Subtype.ext (show t.val=0 by linarith),Subtype.ext (show u.val=0 by linarith)⟩
  · exact (ad _ _ e).elim
  · exact (bc _ _ e).elim
  · obtain ⟨e,j⟩:=bd _ _ e
    have et:=congrArg Subtype.val e; have eu:=congrArg Subtype.val j
    change 2*t.val-1=1 at et; change 2*u.val-1=1 at eu
    exact Or.inr ⟨Subtype.ext (show t.val=1 by linarith),Subtype.ext (show u.val=1 by linarith)⟩
end EmbeddedSurfaces.FourEdgeCircle
#print axioms EmbeddedSurfaces.FourEdgeCircle.four
