import SurfaceConcordance.CellSquare
import SurfaceConcordance.AsphericalTrace

/-! Cubical homotopy extension. The two inputs are the disk and the
relative disk versions of the ordinary homotopy extension property.
Neither mentions a surface or homotopy groups. -/
noncomputable section
namespace SurfaceConcordance
open Geometric
namespace Cell
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  {x : X} {c : Path x x}

def square (a : Fill c) : C(I × I,X) :=
  ⟨fun z => a z.1 z.2,by fun_prop⟩

def diff (a b : Fill c) : PiTwo X x := degree (a.symm.trans b)

theorem diff_self (a : Fill c) : diff a a = 0 :=
  (degree_congr (Path.Homotopic.symm_trans a)).trans (degree_refl x)

theorem diff_add (a b d : Fill c) : diff a b + diff b d = diff a d := by
  unfold diff
  rw [← degree_trans]
  apply degree_congr
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk b) (Path.Homotopic.Quotient.mk b).symm,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

theorem diff_zero {a b : Fill c} (eq : diff a b = 0) : a.Homotopic b := by
  have h := degree_inj (a:=a.symm.trans b) (b:=Path.refl (Path.refl x))
    (eq.trans (degree_refl x).symm)
  have e := (Path.Homotopic.trans_refl a).symm.trans
    ((Path.Homotopic.refl a).hcomp h.symm)
  exact e.trans (((Path.Homotopic.trans_assoc a a.symm b).symm.trans
    ((Path.Homotopic.trans_symm a).hcomp (Path.Homotopic.refl b))).trans
    (Path.Homotopic.refl_trans b))

theorem diff_onto (a : Fill c) (m : PiTwo X x) : ∃ b, diff a b = m := by
  obtain ⟨b,rfl⟩ := degree_onto m
  exact ⟨a.trans b,degree_congr (((Path.Homotopic.trans_assoc a.symm a b).symm.trans
    ((Path.Homotopic.symm_trans a).hcomp (Path.Homotopic.refl b))).trans
    (Path.Homotopic.refl_trans b))⟩

variable {f : C(S,X)} (γ : Path f f)
def trace (v : S) : Path (f v) (f v) := γ.map (evaluateAt v X).continuous

def Fits (z : S) (d : C(I × I,X)) : Prop :=
  (∀ s, d (0,s) = γ s z) ∧ (∀ s, d (1,s) = f z) ∧
  (∀ r, d (r,0) = f z) ∧ (∀ r, d (r,1) = f z)

theorem fits_square (v : S) (a : Fill (trace γ v)) : Fits γ v (square a) := by
  refine ⟨fun s => ?_,fun s => ?_,fun r => (a r).source,fun r => (a r).target⟩
  · change a 0 s = _
    rw [a.source]; rfl
  · change a 1 s = _
    rw [a.target]; rfl

def Across {u v : S} (p : Path u v) (a : Fill (trace γ u)) (b : Fill (trace γ v)) : Prop :=
  ∃ T : Path (square a) (square b), ∀ t, Fits γ (p t) (T t)
end Cell

open Cell
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [LocallyCompactSpace S]
   {f : C(S,X)} (γ : Path f f) {u v : S}

/-- A cube with one unspecified face. The four lateral faces carry a
continuous family of loops based at a moving point, and three are constant
in their square coordinate. Hatcher, Proposition 0.16. -/
axiom External.cube_horn (p : Path u v) (a : Fill (trace γ u)) :
    ∃ b, Across γ p a b

/-- The homotopy extension property of the inclusion of the whole boundary
of a 3-cube. The homotopy of the longitudinal path fixes its endpoints and
the terminal square may also change by a homotopy rel its boundary. -/
axiom External.cube_boundary {p q : Path u v} {a : Fill (trace γ u)}
    {b b' : Fill (trace γ v)} (h : Across γ p a b)
    (hp : p.Homotopic q) (hb : b.Homotopic b') : Across γ q a b'

namespace Cell
variable {γ} {w : S}
theorem across_trans {p : Path u v} {q : Path v w}
    {a : Fill (trace γ u)} {b : Fill (trace γ v)} {d : Fill (trace γ w)}
    (h : Across γ p a b) (k : Across γ q b d) : Across γ (p.trans q) a d := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  refine ⟨A.trans B,fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split <;> [exact hA _; exact hB _]

def slice (z : S) (d : C(I × I,X)) (h : Fits γ z d) : Fill (trace γ z) where
  toFun := fun r => ⟨⟨fun s => d (r,s),by fun_prop⟩,h.2.2.1 r,h.2.2.2 r⟩
  continuous_toFun := Path.continuous_uncurry_iff.mp d.continuous
  source' := by ext s; exact h.1 s
  target' := by ext s; exact h.2.1 s

end Cell
end SurfaceConcordance
