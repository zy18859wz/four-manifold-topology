import SurfaceConcordance.FamilyParityInput
import SurfaceConcordance.CohomBasic

/-! The low-degree singular simplex and path descriptions agree. The
triangle has the actual standard real simplex as its domain. -/
noncomputable section
namespace SurfaceConcordance.LocalOne
open FamilyParity Topology Set
variable {S : Type*} [TopologicalSpace S] {x y z : S}

def TriangleFills (p : Path x y) (q : Path y z) (r : Path x z) : Prop :=
  ∃ σ : C(Triangle,S), (∀ t, σ (edge01 t) = p t) ∧
    (∀ t, σ (edge12 t) = q t) ∧ ∀ t, σ (edge02 t) = r t

theorem filling_relation {p : Path x y} {q : Path y z} {r : Path x z}
    (h : TriangleFills p q r) : (p.trans q).Homotopic r := by
  obtain ⟨σ,a,b,c⟩ := h
  let f := σ.comp triangleMap
  have hx : x = f (0,0) := p.source.symm.trans (a 0).symm
  have hy : y = f (1,0) := p.target.symm.trans (a 1).symm
  have hz : z = f (1,1) := q.target.symm.trans (b 1).symm
  subst x; subst y; subst z
  have hp : p = leg₀.map f.continuous := Path.ext (funext fun t => (a t).symm)
  have hq : q = leg₁.map f.continuous := Path.ext (funext fun t => (b t).symm)
  have hr : r = hypotenuse.map f.continuous := Path.ext (funext fun t => (c t).symm)
  rw [hp,hq,hr,← Path.Homotopic.Quotient.eq,Path.Homotopic.Quotient.mk_trans]
  exact (triangle_relation f).symm

theorem coord (i : Fin 3) : Continuous (fun u : Triangle => u.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem triangle_trans (p : Path x y) (q : Path y z) : TriangleFills p q (p.trans q) := by
  let f : C(Triangle,S) := ⟨fun u => (p.trans q).extend ((u.val 1 + 2 * u.val 2)/2),
    (p.trans q).continuous_extend.comp (((coord 1).add (continuous_const.mul (coord 2))).div_const _)⟩
  refine ⟨f,?_,?_,?_⟩
  · intro t
    change (p.trans q).extend _ = _
    rw [edge01_coordinates]
    change (p.trans q).extend (((t:ℝ) + 2 * 0)/2) = p t
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
      show 2 * (((t:ℝ) + 2 * 0)/2) = t by ring,Path.extend_apply p t.property]
  · intro t
    change (p.trans q).extend _ = _
    rw [edge12_coordinates]
    change (p.trans q).extend ((1 - (t:ℝ) + 2 * t)/2) = q t
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      show 2 * ((1 - (t:ℝ) + 2 * t)/2) - 1 = t by ring,Path.extend_apply q t.property]
  · intro t
    change (p.trans q).extend _ = _
    rw [edge02_coordinates]
    change (p.trans q).extend ((0 + 2 * (t:ℝ))/2) = (p.trans q) t
    rw [show (0 + 2 * (t:ℝ))/2 = t by ring,Path.extend_apply _ t.property]

def toSquare : C(Triangle,I × I) :=
  ⟨fun u => (projIcc 0 1 zero_le_one (1-u.val 0),projIcc 0 1 zero_le_one (u.val 2)),
    (continuous_projIcc.comp (continuous_const.sub (coord 0))).prodMk
      (continuous_projIcc.comp (coord 2))⟩

theorem triangle_square (p : Path x y) (q : Path y z) (r : Path x z) (H : C(I × I,S))
    (a : ∀ t, H (t,0) = p t) (b : ∀ t, H (1,t) = q t) (c : ∀ t, H (t,t) = r t) :
    TriangleFills p q r := by
  refine ⟨H.comp toSquare,?_,?_,?_⟩
  · intro t
    rw [ContinuousMap.comp_apply,← a t]
    congr 1
    simp [toSquare,edge01_coordinates]
  · intro t
    rw [ContinuousMap.comp_apply,← b t]
    congr 1
    simp [toSquare,edge12_coordinates]
  · intro t
    rw [ContinuousMap.comp_apply,← c t]
    congr 1
    simp [toSquare,edge02_coordinates]

end SurfaceConcordance.LocalOne
