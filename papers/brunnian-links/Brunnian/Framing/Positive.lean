module

public import Brunnian.Framing.Basings

/-!
# Choosing the sign of each normal coordinate

Reflection in the complex plane reverses the normal generator and
extends over the chosen tube. The change of basepoint for the face
is retained in the induced homomorphism.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open DiskProduct (fiber)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {L : Link n m}

theorem precompose (f : C(X,Y)) (r : C(X,X)) {x : X} {y : Y}
    (h : r x = x) (p : mk (f x) ≅ mk y) :
    ∃ q : mk (f.comp r x) ≅ mk y,
      ∀ v, basedAction (f.comp r) q v = basedAction f p (mapOfEq r h v) := by
  let a := eqToIso (congrArg mk h)
  exact ⟨(FundamentalGroupoid.map f).mapIso a ≪≫ p,fun v => action_comp r f a p v⟩

theorem reflect_base (u : S n) : (Frame.reflect n).boundary (u,1) = (u,1) :=
  Prod.ext rfl inv_one

theorem reflect_normal (u : S n) :
    mapOfEq (Frame.reflect n).boundary (reflect_base u) (normal u) = (normal u)⁻¹ := by
  let p := revolution.map (fiber u).continuous
  let f := (Frame.reflect n).boundary
  have e : ((p.map f.continuous).cast (reflect_base u).symm (reflect_base u).symm) =
      (laps (-1)).map (fiber u).continuous := by
    apply Path.ext
    funext t
    change (u,(Wedge.turn t)⁻¹) = (u,Wedge.turn t ^ (-1:ℤ))
    rw [zpow_neg_one]
  have a : mapOfEq f (reflect_base u) (normal u) =
      FundamentalGroup.map (fiber u) 1 (loopClass (laps (-1))) := by
    change mapOfEq f (reflect_base u) (loopClass p) =
      loopClass ((laps (-1)).map (fiber u).continuous)
    rw [mapOfEq_apply,← e]
    apply End.ext
    change (Path.Homotopic.Quotient.mk (p.map f.continuous)).cast
        (reflect_base u).symm (reflect_base u).symm = Path.Homotopic.Quotient.mk _
    exact (Path.Homotopic.Quotient.mk_cast (p.map f.continuous) (reflect_base u).symm
      (reflect_base u).symm).symm
  rw [laps_class,zpow_neg_one,map_inv] at a
  exact a

def Positive (f : C(S n × Circle,Rose m)) (u : S n) (i : Fin m) : Prop :=
  ∃ p : mk (f (u,1)) ≅ mk (vertex m),
    basedAction f p (normal u) = loopClass (roseLoop i)

theorem orient_normal {f : C(S n × Circle,Rose m)} {u : S n} {i : Fin m}
    (p : mk (f (u,1)) ≅ mk (vertex m))
    (h : Signed (basedAction f p (normal u)) (loopClass (roseLoop i))) :
    ∃ a : Frame n, Positive (f.comp a.boundary) u i := by
  rcases h with h|h
  · exact ⟨Frame.identity n,p,h⟩
  · obtain ⟨q,hq⟩ := precompose f (Frame.reflect n).boundary (reflect_base u) p
    refine ⟨Frame.reflect n,q,?_⟩
    rw [hq,reflect_normal,map_inv,h,inv_inv]
    rfl

theorem normalize_face (T : AppendixTube.Tubes L) (d : MeridianMap L) (hn : 1 ≤ n)
    (w : ContinuousMap.HomotopyEquiv L.Complement (Wedge (clusterBase n m) (Fin m)))
    (i : Fin m) (u : S n) :
    ∃ a : Frame n, Positive ((onFace T d i).comp a.boundary) u i := by
  obtain ⟨p,hp⟩ := peripheral_letter T d hn w i u
  exact orient_normal p hp

end Brunnian.Framing
