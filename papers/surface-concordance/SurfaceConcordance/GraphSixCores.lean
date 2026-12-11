import SurfaceConcordance.GraphSixFamily

/-! Read the original based core on the extended band itself. The
access path and the outer part of the inward radius cancel. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim reflect)
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def centre (n : ℤ) : N := includeV (Klein.piV (Klein.midpoint n))
def radialOld (n : ℤ) : Path baseN (centre n) :=
  (Klein.access n).map (includeV.continuous.comp Klein.open_piV.continuous)

def centralTurn (n : ℤ) : Path (centre n) (centre n) :=
  ((Klein.lap n).map (includeV.continuous.comp Klein.open_piV.continuous)).cast
    rfl (congrArg includeV (Klein.deck_invariant (Klein.step n) (Klein.midpoint n)).symm)

theorem old_decomposition (n : ℤ) :
    coreN n = FundamentalGroup.fromPath
      ⟦(radialOld n).trans ((centralTurn n).trans (radialOld n).symm)⟧ := by
  let p := (Klein.projected (g:=Klein.step n) (Klein.coreLift n)).map includeV.continuous
  have e : p = (radialOld n).trans ((centralTurn n).trans (radialOld n).symm) := by
    ext t
    change includeV (Klein.piV ((Klein.access n).trans ((Klein.lap n).trans
      (Klein.closing n)) t)) = _
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    exact congrArg includeV (Klein.deck_invariant (Klein.step n) _)
  exact congrArg (fun q : Path baseN baseN => FundamentalGroup.fromPath ⟦q⟧) e

variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

def radialNew (H : oldCircle.Homotopy (f.comp c)) (n : ℤ) :
    Path (f (c 0)) (centre n) := (accessPath H).symm.trans (radialOld n)

theorem radial_cancellation (H : oldCircle.Homotopy (f.comp c)) (n : ℤ) :
    let k := (accessPath H).trans (radialNew H n)
    coreN n = FundamentalGroup.fromPath ⟦k.trans ((centralTurn n).trans k.symm)⟧ := by
  have e : Path.Homotopic.Quotient.mk ((accessPath H).trans (radialNew H n)) =
      Path.Homotopic.Quotient.mk (radialOld n) := by
    unfold radialNew
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
  rw [old_decomposition]
  apply congrArg FundamentalGroup.fromPath
  change Path.Homotopic.Quotient.mk ((radialOld n).trans ((centralTurn n).trans (radialOld n).symm)) =
    Path.Homotopic.Quotient.mk (((accessPath H).trans (radialNew H n)).trans
      ((centralTurn n).trans ((accessPath H).trans (radialNew H n)).symm))
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  conv_rhs =>
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans (centralTurn n),
      Path.Homotopic.Quotient.mk_symm,e]

theorem extended_core (H : oldCircle.Homotopy (f.comp c)) (n : ℤ)
    (b : C(Mobius,N)) (old : ∀ x, b (shrink x) = includedBand n x)
    (added : ∀ z, b (outer z) = H z) :
    (∀ t : I, radialNew H n t = b (reflect.q (Concat.low t,0))) ∧
    (∀ t : I, centralTurn n t = b (reflect.q (Concat.mid,ang ((t:ℝ)/2)))) ∧
    let k := (accessPath H).trans (radialNew H n)
    coreN n = FundamentalGroup.fromPath ⟦k.trans ((centralTurn n).trans k.symm)⟧ := by
  refine ⟨?_,?_,radial_cancellation H n⟩
  · intro t
    rw [radialNew,Path.trans_apply]
    split
    next h =>
      let u : I := ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
      change H (unitInterval.symm u,0) = _
      rw [← added]
      have e : flank (unitInterval.symm u) = Concat.low t := by
        apply Subtype.ext
        change (1-(1-2*(t:ℝ)))/4 = (t:ℝ)/2
        ring
      exact congrArg (fun r => b (reflect.q (r,0))) e
    next h =>
      let u : I := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
      change includeV (Klein.piV (Klein.access n u)) = _
      rw [Klein.access_band]
      change includedBand n (reflect.q (Concat.low u,0)) = _
      rw [← old]
      have e : middle (Concat.low u) = Concat.low t := by
        apply Subtype.ext
        change 1/4+(2*(t:ℝ)-1)/2/2 = (t:ℝ)/2
        ring
      exact congrArg (fun r => b (reflect.q (r,0))) e
  · intro t
    change includeV (Klein.piV (Klein.lap n t)) = _
    rw [Klein.lap_band]
    change includedBand n (reflect.q (Concat.mid,ang ((t:ℝ)/2))) = _
    rw [← old]
    have e : middle Concat.mid = Concat.mid := by
      apply Subtype.ext
      change (1/4:ℝ)+(1/2)/2 = 1/2
      norm_num
    exact congrArg (fun r => b (reflect.q (r,ang ((t:ℝ)/2)))) e
end SurfaceConcordance.GraphBuild.Cyclic

