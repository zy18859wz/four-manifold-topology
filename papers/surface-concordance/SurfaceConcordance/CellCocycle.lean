import SurfaceConcordance.CellDifference
import SurfaceConcordance.CohomBasic

/-! The cellular obstruction in the path model of the universal cover.
Evaluate on an edge by transporting a vertex filling and comparing the end
square to the chosen one. The convention for g*h is h followed by g. -/
noncomputable section
namespace SurfaceConcordance.Cell
open Geometric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [LocallyCompactSpace S]
   {f : C(S,X)} {γ : Path f f} {v : S} (a : Fill (trace γ v))

theorem carry_exists (g : FundamentalGroup S v) :
    ∃ b, ∀ p : Path v v, FundamentalGroup.fromPath ⟦p⟧ = g → Across γ p a b := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨b,hb⟩ := External.cube_horn γ p a
  refine ⟨b,fun q eq => External.cube_boundary γ hb (Path.Homotopic.Quotient.eq.mp ?_)
    (Path.Homotopic.refl b)⟩
  exact hp.trans (congrArg FundamentalGroup.toPath eq).symm

def carry (g : FundamentalGroup S v) := (carry_exists a g).choose
def cochain (g : FundamentalGroup S v) : PiTwo X (f v) := diff a (carry a g)
def coeff (f : C(S,X)) (v : S) := (piTwoRep X (f v)).comp (FundamentalGroup.map f v)

theorem compute {g : FundamentalGroup S v} {p : Path v v} {b : Fill (trace γ v)}
    (e : FundamentalGroup.fromPath ⟦p⟧ = g) (h : Across γ p a b) :
    cochain a g = diff a b := by
  have he := across_unique ((carry_exists a g).choose_spec p e) h
  exact degree_congr ((Path.Homotopic.refl a.symm).hcomp he)

theorem carry_diff (b : Fill (trace γ v)) (g : FundamentalGroup S v) :
    diff (carry a g) (carry b g) = coeff f v g (diff a b) := by
  obtain ⟨p,e⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have eq : FundamentalGroup.fromPath ⟦p⟧ = g := congrArg FundamentalGroup.fromPath e
  have h := diff_transport ((carry_exists a g).choose_spec p eq) ((carry_exists b g).choose_spec p eq)
  rw [eq] at h
  exact h.symm

theorem cocycle (g h : FundamentalGroup S v) :
    cochain a (g*h) = cochain a g + coeff f v g (cochain a h) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
  have ep : FundamentalGroup.fromPath ⟦p⟧ = g := congrArg FundamentalGroup.fromPath hp
  have eq : FundamentalGroup.fromPath ⟦q⟧ = h := congrArg FundamentalGroup.fromPath hq
  have e : FundamentalGroup.fromPath ⟦q.trans p⟧ = g * h := by rw [← ep,← eq]; rfl
  have tr := across_trans ((carry_exists a h).choose_spec q eq)
    ((carry_exists (carry a h) g).choose_spec p ep)
  rw [compute a e tr]
  exact (diff_add a (carry a g) (carry (carry a h) g)).symm.trans
    (congrArg (diff a (carry a g) + ·) (carry_diff a (carry a h) g))

theorem change_vertex (b : Fill (trace γ v)) (g : FundamentalGroup S v) :
    cochain b g = cochain a g + (coeff f v g (diff a b) - diff a b) := by
  rw [← carry_diff a b g]
  unfold cochain
  have e : diff a b + diff b (carry b g) =
      diff a (carry a g) + diff (carry a g) (carry b g) :=
    (diff_add a b _).trans (diff_add a _ _).symm
  rw [← add_sub_assoc,← e,add_comm (diff a b),add_sub_cancel_right]

include a in
theorem clear_primary (h : H1Vanishing (coeff f v)) :
    ∃ b : Fill (trace γ v), ∀ p : Path v v, Across γ p b b := by
  obtain ⟨m,hm⟩ := h (cochain a) (cocycle a)
  obtain ⟨b,hb⟩ := diff_onto a (-m)
  refine ⟨b,fun p => ?_⟩
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have e : cochain b g = 0 := by
    rw [change_vertex a b g,hb,hm,map_neg]
    abel
  exact External.cube_boundary γ ((carry_exists b g).choose_spec p rfl)
    (Path.Homotopic.refl p) (diff_zero (a:=b) (b:=carry b g) e).symm

/-- Restricting to any oriented loop edges gives a cellular cocycle.
On every null word the sum with the successive transports is zero. -/
def incidence : List (FundamentalGroup S v) → PiTwo X (f v)
  | [] => 0
  | g :: l => cochain a g + coeff f v g (incidence l)

theorem incidence_eval (l : List (FundamentalGroup S v)) :
    incidence a l = cochain a l.prod := by
  induction l with
  | nil =>
    have e := cocycle a 1 1
    simp at e
    simpa [incidence] using e.symm
  | cons k t ih => rw [incidence,ih,List.prod_cons,cocycle]

theorem face_zero (l : List (FundamentalGroup S v)) (word : l.prod = 1) :
    incidence a l = 0 := by
  rw [incidence_eval,word]
  have e := cocycle a 1 1
  simpa using e

end SurfaceConcordance.Cell
