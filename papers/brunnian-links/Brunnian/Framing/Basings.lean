module

public import Brunnian.Framing.Action
public import Brunnian.Framing.Change
public import Brunnian.EdgeCover.MeridianMap
public import Brunnian.AppendixTube.Meridian

/-!
# Based restrictions to the peripheral products

For each face a single change of basepoint suffices for all of its
loops. Its normal generator is sent to the prescribed letter up to
inversion. The inverse comparison conjugates the entire peripheral
subgroup, so the commutation calculation is unaffected.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix AppendixTube EdgeCover Bouquet Pinch
open scoped unitInterval ContinuousMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m : ℕ} {L : Link n m}

def basedAction (f : C(X,Y)) {x : X} {y : Y} (p : mk (f x) ≅ mk y) :
    FundamentalGroup X x →* FundamentalGroup Y y :=
  p.conj.toMonoidHom.comp (FundamentalGroup.map f x)

theorem action_of_eq (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) :
    basedAction f (eqToIso (congrArg mk h)) = mapOfEq f h := rfl

theorem action_comp (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (p : mk (f x) ≅ mk y) (q : mk (g y) ≅ mk z) (v : FundamentalGroup X x) :
    basedAction (g.comp f) ((FundamentalGroupoid.map g).mapIso p ≪≫ q) v =
      basedAction g q (basedAction f p v) := by
  change ((FundamentalGroupoid.map g).mapIso p ≪≫ q).conj (FundamentalGroup.map (g.comp f) x v) =
    q.conj (FundamentalGroup.map g y (p.conj (FundamentalGroup.map f x v)))
  erw [Iso.trans_conj,← DiskProduct.composite]
  exact congrArg q.conj (congrArg End.of
    ((FundamentalGroupoid.map g).map_conj p (FundamentalGroup.map f x v)).symm)

theorem conjugating {x : X} (w v : FundamentalGroup X x) :
    ∃ k : mk x ≅ mk x, k.conj v = w * v * w⁻¹ := by
  let k := (Groupoid.isoEquivHom (mk x) (mk x)).symm w.asHom
  have h : w⁻¹ = End.of k.inv := by
    apply inv_eq_of_mul_eq_one_left
    exact congrArg End.of k.hom_inv_id
  refine ⟨k,?_⟩
  rw [h]
  apply End.ext
  rw [Iso.conj_apply_asHom,End.mul_asHom,End.mul_asHom]
  rfl

def landing (T : AppendixTube.Tubes L) (i : Fin m) : C(S n × Circle,L.Complement) :=
  T.incl.comp (T.face i)

def onFace (T : AppendixTube.Tubes L) (d : MeridianMap L) (i : Fin m) : C(S n × Circle,Rose m) :=
  d.f.comp (landing T i)

theorem compare_normal (T : AppendixTube.Tubes L) (i : Fin m) (u : S n) (b : L.Complement)
    (β : Path b (landing T i (u,1))) :
    L.IsMeridian b i (basedAction (landing T i) (basing β) (normal u)) :=
  T.isMeridian_external i u β

theorem match_normal (T : AppendixTube.Tubes L) (hn : 1 ≤ n) (i : Fin m) (u : S n) {b : L.Complement}
    (β : Path b (landing T i (u,1))) {μ : FundamentalGroup L.Complement b}
    (hμ : L.IsMeridian b i μ) :
    ∃ p : mk (landing T i (u,1)) ≅ mk b, Signed (basedAction (landing T i) p (normal u)) μ := by
  obtain ⟨w,hw⟩ := hμ.conjugate (compare_normal T i u b β) hn
  obtain ⟨k,hk⟩ := conjugating w μ
  rw [← hk] at hw
  refine ⟨basing β ≪≫ k.symm,?_⟩
  have e := hw.map k.symm.conj
  rw [Iso.symm_self_conj] at e
  change Signed ((basing β ≪≫ k.symm).conj _) _
  rw [Iso.trans_conj]
  exact e

theorem peripheral_letter (T : AppendixTube.Tubes L) (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) (i : Fin m) (u : S n) :
    ∃ p : mk (onFace T d i (u,1)) ≅ mk (vertex m),
      Signed (basedAction (onFace T d i) p (normal u)) (loopClass (roseLoop i)) := by
  obtain ⟨μ,hμ,e⟩ := d.letter i
  obtain ⟨p,hp⟩ := match_normal T hn i u (joined_of_wedge hn w d.b _).somePath hμ
  let q := eqToIso (congrArg mk d.base)
  refine ⟨(FundamentalGroupoid.map d.f).mapIso p ≪≫ q,?_⟩
  have he := action_comp (landing T i) d.f p q (normal u)
  have s : Signed (basedAction d.f q (basedAction (landing T i) p (normal u)))
      (mapOfEq d.f d.base μ) := hp.map (mapOfEq d.f d.base)
  rw [e,← he] at s
  exact s

end Brunnian.Framing
