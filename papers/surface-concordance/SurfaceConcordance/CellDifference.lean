import SurfaceConcordance.CellTransport
import SurfaceConcordance.ConcatTrack

/-! Differences of vertex fillings are transported by the actual natural
action on the second homotopy group. This is the coefficient check. -/
noncomputable section
namespace SurfaceConcordance.Cell
open Concat unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  {x : X} {c : Path x x}

def joinSquares (a b : C(I × I,X)) (z : Fin 2 → I) : X :=
  if z 0 ≤ mid then a (σ (unlow (z 0)), z 1) else b (unhigh (z 0), z 1)

theorem join_apply (a b : Fill c) (z : Fin 2 → I) :
    joinSquares (square a) (square b) z = cube (a.symm.trans b) z := by
  change _ = (a.symm.trans b) (z 0) (z 1)
  rw [Path.trans_apply]
  unfold joinSquares
  by_cases h : (z 0 : ℝ) ≤ 1/2
  · rw [if_pos (show z 0 ≤ mid from h),dif_pos h]
    exact congrArg (fun r => a.symm r (z 1)) (Set.projIcc_of_mem zero_le_one _)
  · rw [if_neg (show ¬ z 0 ≤ mid from h),dif_neg h]
    exact congrArg (fun r => b r (z 1)) (Set.projIcc_of_mem zero_le_one _)

variable {f : C(S,X)} {γ : Path f f} {v : S}

theorem join_continuous {p : Path v v} {a b d e : Fill (trace γ v)}
    (T : Path (square a) (square b)) (hT : ∀ t, Fits γ (p t) (T t))
    (U : Path (square d) (square e)) (hU : ∀ t, Fits γ (p t) (U t)) :
    Continuous (fun z : I × (Fin 2 → I) => joinSquares (T z.1) (U z.1) z.2) := by
  unfold joinSquares
  have c := unlow_cont
  have k := unhigh_cont
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
  intro z h
  rw [h,show unlow mid = 1 from unlow_low 1,show unhigh mid = 0 by
      rw [mid,join_eq,unhigh_high]]
  simp only [symm_one]
  exact ((hT z.1).1 _).trans ((hU z.1).1 _).symm

theorem diff_transport {p : Path v v} {a b d e : Fill (trace γ v)}
    (h : Across γ p a b) (k : Across γ p d e) :
    piTwoRep X (f v) (FundamentalGroup.map f v (FundamentalGroup.fromPath ⟦p⟧))
      (diff a d) = diff b e := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨U,hU⟩ := k
  apply (piTwoRep_spec (p.map f.continuous) (cube (a.symm.trans d))
    (cube (b.symm.trans e))).mpr
  refine ⟨⟨⟨_,join_continuous T hT U hU⟩,?_,?_⟩,?_⟩
  · intro z
    change joinSquares (T 0) (U 0) z = _
    rw [T.source,U.source]
    exact join_apply _ _ _
  · intro z
    change joinSquares (T 1) (U 1) z = _
    rw [T.target,U.target]
    exact join_apply _ _ _
  · intro t z hz
    let A := slice (γ:=γ) (p t) (T t) (hT t)
    let B := slice (γ:=γ) (p t) (U t) (hU t)
    exact (join_apply A B z).trans ((cube (A.symm.trans B)).property z hz)

theorem across_unique {p : Path v v} {a b d : Fill (trace γ v)}
    (h : Across γ p a b) (k : Across γ p a d) : b.Homotopic d := by
  apply diff_zero
  rw [← diff_transport h k,diff_self a,map_zero]

end SurfaceConcordance.Cell
