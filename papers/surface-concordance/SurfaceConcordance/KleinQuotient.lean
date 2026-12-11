import SurfaceConcordance.Band
import SurfaceConcordance.Tracks
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle

/-! Reflection mapping tori. The circle parameter u is s/2, so moving
one step along s adds the nonzero half-period. -/
noncomputable section
namespace SurfaceConcordance.Klein
open Topology Set
open Band (half half_add_half half_ne_zero)

structure Flip (X : Type*) [TopologicalSpace X] where
  d : X → X
  inv : Function.Involutive d
  cont : Continuous d

namespace Flip
variable {X : Type*} [TopologicalSpace X] (F : Flip X)
def turn (z : X × UnitAddCircle) : X × UnitAddCircle := (F.d z.1,z.2 + half)

theorem twice : Function.Involutive F.turn := by
  rintro ⟨x,u⟩
  simp [turn,F.inv _,add_assoc,half_add_half]

theorem free (z) : F.turn z ≠ z := by
  intro h
  exact half_ne_zero (add_left_cancel ((congrArg Prod.snd h).trans (add_zero z.2).symm))

theorem cont_turn : Continuous F.turn :=
  (F.cont.comp continuous_fst).prodMk (continuous_snd.add continuous_const)

def relation : Setoid (X × UnitAddCircle) where
  r x y := y = x ∨ y = F.turn x
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (F.twice x).symm
    trans := by
      rintro x y z (rfl|rfl) (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (F.twice x) }

abbrev Total := Quotient F.relation
def q (z : X × UnitAddCircle) : F.Total := Quotient.mk _ z

theorem eq (z w) : F.q z = F.q w ↔ w = z ∨ w = F.turn z := Quotient.eq

theorem surj : Function.Surjective F.q := Quotient.mk_surjective
theorem continuous_q : Continuous F.q := continuous_quot_mk
theorem q_turn (z) : F.q (F.turn z) = F.q z := ((F.eq _ _).mpr (.inr rfl)).symm

theorem cov [T2Space X] : IsCoveringMap F.q :=
  Band.covering_of_involution F.turn F.twice F.free F.cont_turn F.q
    isQuotientMap_quotient_mk' F.eq

theorem quotient [T2Space X] : IsOpenQuotientMap F.q :=
  ⟨F.surj,F.continuous_q,F.cov.isOpenMap⟩

instance hausdorff [T2Space X] : T2Space F.Total := by
  apply (t2Space_iff_of_isOpenQuotientMap F.quotient).mpr
  have heq : {p : (X × UnitAddCircle) × (X × UnitAddCircle) | F.q p.1 = F.q p.2} =
      {p | p.2 = p.1} ∪ {p | p.2 = F.turn p.1} := Set.ext fun p => F.eq _ _
  rw [heq]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (F.cont_turn.comp continuous_fst))

def descend {Y : Type*} [TopologicalSpace Y] (g : C(X × UnitAddCircle,Y))
    (h : ∀ z, g (F.turn z) = g z) : C(F.Total,Y) :=
  ⟨Quotient.lift g (by
    intro a b e
    change b = a ∨ b = F.turn a at e
    rcases e with rfl|rfl
    · rfl
    · exact (h a).symm), continuous_quot_lift _ g.continuous⟩

def induce {Y : Type*} [TopologicalSpace Y] (G : Flip Y) (g : C(X,Y))
    (h : ∀ z, g (F.d z) = G.d (g z)) : C(F.Total,G.Total) :=
  F.descend ⟨fun z => G.q (g z.1,z.2),G.continuous_q.comp
    ((g.continuous.comp continuous_fst).prodMk continuous_snd)⟩ (by
    intro z
    change G.q (g (F.d z.1),z.2 + half) = G.q (g z.1,z.2)
    rw [h]
    exact G.q_turn (g z.1,z.2))

theorem induce_injective {Y : Type*} [TopologicalSpace Y] (G : Flip Y) (g : C(X,Y))
    (h : ∀ z, g (F.d z) = G.d (g z)) (hg : Function.Injective g) :
    Function.Injective (F.induce G g h) := by
  intro a b e
  obtain ⟨⟨x,u⟩,rfl⟩ := F.surj a
  obtain ⟨⟨y,v⟩,rfl⟩ := F.surj b
  change G.q (g x,u) = G.q (g y,v) at e
  apply (F.eq _ _).mpr
  rcases (G.eq _ _).mp e with eq | eq
  · exact .inl (Prod.ext (hg (congrArg Prod.fst eq)) (Prod.mk.inj eq).2)
  · exact .inr (Prod.ext (hg ((congrArg Prod.fst eq).trans (h x).symm)) (Prod.mk.inj eq).2)
end Flip

abbrev Circle := UnitAddCircle
abbrev Ann := I × Circle
def reflect : Flip I := ⟨unitInterval.symm,unitInterval.symm_symm,unitInterval.continuous_symm⟩
def mirror : Flip Circle := ⟨Neg.neg,neg_neg,continuous_neg⟩
def joint : Flip Ann := ⟨fun z => (reflect.d z.1,mirror.d z.2),
  fun _ => Prod.ext (reflect.inv _) (mirror.inv _),
  (reflect.cont.comp continuous_fst).prodMk (mirror.cont.comp continuous_snd)⟩

abbrev Bottle := mirror.Total
abbrev V := joint.Total
abbrev Mobius := reflect.Total

def forget : C(V,Bottle) := joint.induce mirror ContinuousMap.snd (fun _ => rfl)

def arc (n : ℤ) : C(I,Ann) :=
  ⟨fun r => (r,((n:ℝ)*r : ℝ)),by fun_prop⟩

theorem int_zero (n : ℤ) : ((n : ℝ) : Circle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by simp⟩

theorem arc_compatible (n : ℤ) (r : I) : arc n (reflect.d r) = joint.d (arc n r) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (((n:ℝ) * (1-(r:ℝ)) : ℝ) : Circle) = -(((n:ℝ) * (r:ℝ) : ℝ) : Circle)
  rw [mul_sub,mul_one,AddCircle.coe_sub,int_zero,zero_sub]

def band (n : ℤ) : C(Mobius,V) := reflect.induce joint (arc n) (arc_compatible n)

theorem band_closed (n : ℤ) : IsClosedEmbedding (band n) :=
  (band n).continuous.isClosedEmbedding (reflect.induce_injective joint _ _
    (fun _ _ e => congrArg Prod.fst e))

def torus : C(Circle × Circle,V) :=
  ⟨fun p => joint.q ((0,p.1),p.2),joint.continuous_q.comp (by fun_prop)⟩

theorem torus_closed : IsClosedEmbedding torus := by
  apply torus.continuous.isClosedEmbedding
  intro z w h
  rcases (joint.eq _ _).mp h with e|e
  · exact Prod.ext (congrArg (fun x => x.1.2) e).symm (congrArg Prod.snd e).symm
  · have k : (0:I) = unitInterval.symm 0 := congrArg (fun x => x.1.1) e
    simp at k

def rim : C(Circle,Mobius) :=
  ⟨fun p => reflect.q (0,p),reflect.continuous_q.comp (by fun_prop)⟩

theorem common_boundary (n : ℤ) (u : Circle) : band n (rim u) = torus (0,u) := by
  change joint.q ((0,((n:ℝ)*(↑(0:I):ℝ):ℝ)),u) = joint.q ((0,0),u)
  simp

theorem band_meets_torus (n : ℤ) (z : Mobius) :
    band n z ∈ range torus ↔ z ∈ range rim := by
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨⟨r,u⟩,rfl⟩ := reflect.surj z
    change joint.q ((0,w.1),w.2) = joint.q (arc n r,u) at e
    rcases (joint.eq _ _).mp e with h|h
    · have hr : r = 0 := congrArg (fun x => x.1.1) h
      subst r
      exact ⟨u,rfl⟩
    · have hr : r = reflect.d 0 := congrArg (fun x => x.1.1) h
      subst r
      exact ⟨u+half, (reflect.eq _ _).mpr (.inr (Prod.ext rfl (by
        change u = u+half+half
        rw [add_assoc,half_add_half,add_zero])))⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(0,u),(common_boundary n u).symm⟩

end SurfaceConcordance.Klein

