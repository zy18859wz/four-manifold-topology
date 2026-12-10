import EmbeddedSurfaces.Geometry.RimCrossing

/-! Twisting a normal parallel through the actual tubular coordinates changes
the based longitude by the corresponding meridian power. -/

noncomputable section
open Set ContinuousMap
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Rim
open OAI.AlgebraicTopology.VanKampen RimIncidence

/-- Follow the section with angle p(t) in a moving family of circles. -/
def diagonalPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) {x y : X} (p : Path x y) : Path (f x) (g y) where
  toFun t := H (t,p t)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk p.continuous)
  source' := by simp
  target' := by simp

/-- The diagonal of the parameter square is homotopic relative to its
endpoints to the lower and right edges, in traversal order. -/
theorem diagonalPath_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) {x y : X} (p : Path x y) :
    (diagonalPath H p).Homotopic ((H.evalAt x).trans (p.map g.continuous)) := by
  set G : C(I × I,Y) := H.toContinuousMap.comp (.prodMap (.id _) p)
  set a : Path ((0,0) : I × I) (1,1) := Path.id.prod Path.id
  set b : Path ((0,0) : I × I) (1,1) := .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
  have sq : a.Homotopy b := Path.Homotopic.prodHomotopy (.symm (.transRefl _)) (.symm (.reflTrans _))
  refine ⟨((sq.map G).pathCast ?_ ?_).cast ?_ ?_⟩
  all_goals aesop (add simp [Path.trans_apply, diagonalPath])

namespace Cutoff

/-- A smooth n-turn normal rotation parametrized by the real unit interval. -/
def turns (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((2 * Real.pi) * ((n : ℝ) * t.val))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_two_pi_mul_int]

theorem winding_turns (n : ℤ) : winding (1 : Circle) (toLoop (.mk (turns n))) = .ofAdd n := by
  let γ := (turns n).map angleEquiv.symm.continuous
  let f : C(I,ℝ) := ⟨fun t => (n : ℝ) * t.val, by fun_prop⟩
  have he : (fun x : ℝ => (x : AddCircle (1 : ℝ))) ∘ f = γ := by
    funext t
    apply angleEquiv.injective
    change angleEquiv ((f t : ℝ) : AddCircle (1 : ℝ)) = angleEquiv (angleEquiv.symm (turns n t))
    rw [Homeomorph.apply_symm_apply]
    simp only [angleEquiv, AddCircle.homeomorphCircle_apply, f, ContinuousMap.coe_mk, AddCircle.toCircle_apply_mk, turns, Path.coe_mk_mk]
    simp
  have hh := AddCircle.windingNumber_eq_div γ f he
  change AddCircle.windingNumber (.of (.mk γ)) = n
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)) : ℝ) = n by simpa [f] using hh)

end Cutoff
namespace FramedTube

variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)

abbrev endCircle (s : Cutoff k) := s.shellInclusion.comp (s.rimCircle s.d)

abbrev constantLongitude (z : Circle) : Loops (Cutoff.SliceExterior k) (endCircle s z) :=
  T.framedLongitude z

/-- Close the framed section through p(t) with the same outside path at both
ends as the ordinary constant-angle parallel. -/
def twistedLongitude {z : Circle} (p : Path z z) : Loops (Cutoff.SliceExterior k) (endCircle s z) :=
  toLoop (.mk ((oldCrossing (s := s) z).symm.trans (diagonalPath T.sweepNew p)))

/-- A varying angular section gives precisely its winding number of extra
positive meridians at the right end. -/
theorem twisting_formula {z : Circle} (p : Path z z) :
    T.twistedLongitude p = T.constantLongitude z * meridian (endCircle s) z ^
      (winding z (toLoop (.mk p))).toAdd := by
  let a := toLoop (.mk p)
  let m := endCircle s
  have he : onLoops m z a = meridian m z ^ (winding z a).toAdd := by
    rw [meridian, ← map_zpow]
    apply congrArg
    apply (winding z).injective
    simp only [map_zpow, MulEquiv.apply_symm_apply]
    exact MonoidHom.apply_mint Zc (MonoidHom.id Zc) (winding z a)
  change T.twistedLongitude p = T.constantLongitude z * meridian m z ^ (winding z a).toAdd
  rw [← he]
  apply toPathClass_injective
  rw [toPathClass_mul]
  change (.mk ((oldCrossing (s := s) z).symm.trans (diagonalPath T.sweepNew p)) : Arrow _ _) =
    (.mk ((oldCrossing (s := s) z).symm.trans (T.newCrossing z)) : Arrow _ _).trans
      (.mk (p.map m.continuous))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr (diagonalPath_homotopic T.sweepNew p),
    Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.trans_assoc ..).symm

theorem twist_by_integer (n : ℤ) :
    T.twistedLongitude (Cutoff.turns n) = T.constantLongitude 1 * meridian (endCircle s) 1 ^ n := by
  rw [T.twisting_formula,Cutoff.winding_turns]
  rfl

/-- The integer twist that makes the longitude null for a character sending
the positive meridian to +1. -/
def zeroTwist (χ : Loops (Cutoff.SliceExterior k) (endCircle s 1) →* Zc) : ℤ :=
  -(χ (T.constantLongitude 1)).toAdd

theorem character_twist (χ : Loops (Cutoff.SliceExterior k) (endCircle s 1) →* Zc)
    (hm : χ (meridian (endCircle s) 1) = .ofAdd 1) (n : ℤ) :
    (χ (T.twistedLongitude (Cutoff.turns n))).toAdd = (χ (T.constantLongitude 1)).toAdd + n := by
  rw [T.twist_by_integer,map_mul,map_zpow,hm]
  simp

theorem zeroTwist_unique (χ : Loops (Cutoff.SliceExterior k) (endCircle s 1) →* Zc)
    (hm : χ (meridian (endCircle s) 1) = .ofAdd 1) (n : ℤ) :
    χ (T.twistedLongitude (Cutoff.turns n)) = 1 ↔ n = T.zeroTwist χ := by
  change (χ (T.twistedLongitude (Cutoff.turns n))).toAdd = 0 ↔ _
  rw [T.character_twist χ hm]
  unfold zeroTwist
  omega

end FramedTube
end EmbeddedSurfaces.Geometry.Rim
