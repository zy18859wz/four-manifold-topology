import SurfaceConcordance.KleinQuotient
import SurfaceConcordance.IndexTwo
import Mathlib.Analysis.Complex.Basic

/-! The closed disk bundle associated to a double covering by the
reflection (x,y) ↦ (-x,y).  The orientation cover gives D(L ⊕ ℝ). -/
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

structure Double (π : C(E,B)) where
  deck : E → E
  involution : Function.Involutive deck
  free : ∀ x,deck x ≠ x
  cont : Continuous deck
  fibers : ∀ x y, π x = π y ↔ y = x ∨ y = deck x
  covering : IsCoveringMap π
  onto : Function.Surjective π

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)
def reflect (z : Disk) : Disk := ⟨-conj z.val, by
  simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg,Complex.norm_conj] using z.property⟩

theorem reflect_cont : Continuous reflect := by unfold reflect; fun_prop
theorem reflect_twice : Function.Involutive reflect := by
  intro z
  apply Subtype.ext
  simp [reflect]

namespace Double
variable (D : Double π)

include D in
theorem two (b : B) : Nat.card (π ⁻¹' {b}) = 2 := by
  obtain ⟨x,rfl⟩ := D.onto b
  let f : Bool → ↥(π ⁻¹' {π x}) := fun i => if i then
    ⟨D.deck x, ((D.fibers x _).mpr (.inr rfl)).symm⟩ else ⟨x,rfl⟩
  have hi : Function.Injective f := by
    intro a b e
    cases a <;> cases b
    · rfl
    · exact False.elim (D.free x (congrArg Subtype.val e).symm)
    · exact False.elim (D.free x (congrArg Subtype.val e))
    · rfl
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rcases (D.fibers x y).mp (show π y = π x from hy).symm with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm).trans (by simp)

def turn (z : E × Disk) : E × Disk := (D.deck z.1,reflect z.2)

theorem twice : Function.Involutive D.turn := fun z => Prod.ext (D.involution _) (reflect_twice _)

theorem free_turn (z) : D.turn z ≠ z := fun h => D.free z.1 (congrArg Prod.fst h)

theorem cont_turn : Continuous D.turn :=
  (D.cont.comp continuous_fst).prodMk (reflect_cont.comp continuous_snd)

def relation : Setoid (E × Disk) where
  r x y := y = x ∨ y = D.turn x
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (D.twice x).symm
    trans := by
      rintro x y z (rfl|rfl) (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (D.twice x) }

abbrev Total := Quotient D.relation
def q (z : E × Disk) : D.Total := Quotient.mk _ z

theorem eq (z w) : D.q z = D.q w ↔ w = z ∨ w = D.turn z := Quotient.eq

theorem surj : Function.Surjective D.q := Quotient.mk_surjective
theorem continuous_q : Continuous D.q := continuous_quot_mk
theorem q_turn (z) : D.q (D.turn z) = D.q z := ((D.eq _ _).mpr (.inr rfl)).symm

theorem cov [T2Space E] : IsCoveringMap D.q :=
  Band.covering_of_involution D.turn D.twice D.free_turn D.cont_turn D.q
    isQuotientMap_quotient_mk' D.eq

theorem quotient [T2Space E] : IsOpenQuotientMap D.q :=
  ⟨D.surj,D.continuous_q,D.cov.isOpenMap⟩

instance hausdorff [T2Space E] : T2Space D.Total := by
  apply (t2Space_iff_of_isOpenQuotientMap D.quotient).mpr
  have heq : {p : (E × Disk) × (E × Disk) | D.q p.1 = D.q p.2} =
      {p | p.2 = p.1} ∪ {p | p.2 = D.turn p.1} := Set.ext fun p => D.eq _ _
  rw [heq]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (D.cont_turn.comp continuous_fst))

def descend {Y : Type*} [TopologicalSpace Y] (g : C(E × Disk,Y))
    (h : ∀ z, g (D.turn z) = g z) : C(D.Total,Y) :=
  ⟨Quotient.lift g (by
    intro a b e
    change b = a ∨ b = D.turn a at e
    rcases e with rfl|rfl
    · rfl
    · exact (h a).symm), continuous_quot_lift _ g.continuous⟩


def projection : C(D.Total,B) := D.descend (π.comp ContinuousMap.fst)
  (fun z => ((D.fibers z.1 _).mpr (.inr rfl)).symm)

theorem project (z : E × Disk) : D.projection (D.q z) = π z.1 := rfl

def pos (r : I) : Disk := ⟨r.val,by simpa [Metric.mem_closedBall,abs_of_nonneg r.property.1]
  using r.property.2⟩

def lift (r : I) : C(E,D.Total) :=
  ⟨fun x => D.q (x,pos r),D.continuous_q.comp (continuous_id.prodMk continuous_const)⟩

theorem lift_over (r : I) : D.projection.comp (D.lift r) = π := rfl

theorem lift_closed [T2Space E] [CompactSpace E] (r : I) (hr : 0 < r.val) :
    IsClosedEmbedding (D.lift r) := by
  apply (D.lift r).continuous.isClosedEmbedding
  intro x y e
  rcases (D.eq (x,pos r) (y,pos r)).mp e with h|h
  · exact (congrArg Prod.fst h).symm
  · have bad := congrArg (fun p : E × Disk => p.2.val.re) h
    simp [turn,pos,reflect] at bad
    linarith

end Double
end SurfaceConcordance.DiskBundle
