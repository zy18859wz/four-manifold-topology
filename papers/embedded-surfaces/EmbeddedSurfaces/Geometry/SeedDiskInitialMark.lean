import EmbeddedSurfaces.Geometry.SeedDiskMeridian
import EmbeddedSurfaces.Geometry.RimDisjointMeridian
import EmbeddedSurfaces.Geometry.SeedDiskHistory

/-! Coherence of the initial meridian at every disk of the round seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskInitialMark
open Rim Rim.DisjointMeridian RimIncidence DiskChart OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
open Function

private theorem successive {X : Type} [TopologicalSpace X] {x y z : X}
    (a : Path x y) (b : Path y z) (m : Loops X z) :
    atStart a (atStart b m) = atStart (a.trans b) m := by
  apply toPathClass_injective
  simp [atStart,Path.Homotopic.Quotient.mk_trans,rev_trans,Path.Homotopic.Quotient.trans_assoc]

private theorem independent {X : Type} [TopologicalSpace X] {x y : X}
    (e : Loops X x ≃* Zc) (a b : Path x y) (m : Loops X y) :
    atStart a m = atStart b m := by
  let u := toLoop (Path.Homotopic.Quotient.mk a ▷ (Path.Homotopic.Quotient.mk b).symm)
  let n := atStart b m
  have conj : u*n*u⁻¹ = atStart a m := by
    apply toPathClass_injective
    simp [u,n,atStart,rev_trans,Path.Homotopic.Quotient.trans_assoc]
  have comm : u*n = n*u := e.injective (by rw [map_mul,map_mul,mul_comm])
  exact conj.symm.trans (by rw [comm,mul_assoc,mul_inv_cancel, mul_one])

private theorem inducedByHomotopy {X : Type} [TopologicalSpace X] {f : C(X,X)}
    (H : f.Homotopy (ContinuousMap.id X)) (x : X) (m : Loops X x) :
    onLoops f x m = atStart (H.evalAt x) m := by
  let a := Path.Homotopic.Quotient.mk (H.evalAt x)
  have idm (q : Arrow x x) : q.map (ContinuousMap.id X) = q := by
    induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  have nat : (toPathClass m).map f ▷ a = a ▷ (toPathClass m).map (ContinuousMap.id X) :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass m)
  rw [idm] at nat
  apply toPathClass_injective
  change (toPathClass m).map f = a ▷ toPathClass m ▷ a.symm
  calc
    _ = ((toPathClass m).map f ▷ a) ▷ a.symm := by simp [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by rw [nat,Path.Homotopic.Quotient.trans_assoc]

variable {g : ℕ} {i j : Fin g} {d e : ℝ} (hd : 0<d) (he : 0<e)
private abbrev disk (i : Fin g) (hd : 0<d) := DiskMeridian.affine i d hd

private theorem angular_m (i : Fin g) : onLoops Tube.angular (disk i hd 1) (meridian (disk i hd) 1) =
    atStart ((DiskMeridian.homotopy i d hd).evalAt 1) ((winding (1:Circle)).symm (.ofAdd 1)) := by
  unfold meridian
  rw [← onLoops_comp]
  exact inducedByHomotopy (DiskMeridian.homotopy i d hd) _ _

private theorem angular_inj (i : Fin g) : Injective (onLoops Tube.angular (disk i hd 1)) := by
  let f := Tube.angular.comp (disk i hd)
  let H := DiskMeridian.homotopy i d hd
  let E : ContinuousMap.HomotopyEquiv Circle Circle := ⟨f,.id _,⟨H⟩,⟨H⟩⟩
  have hn : Injective (onLoops f 1) := (loopEquiv E 1).injective
  intro a b h
  obtain ⟨c,rfl⟩ := (DiskMeridian.affineEquiv i d hd 1).surjective a
  obtain ⟨w,rfl⟩ := (DiskMeridian.affineEquiv i d hd 1).surjective b
  apply congrArg
  apply hn
  exact (onLoops_comp _ _ _ _).trans (h.trans (onLoops_comp _ _ _ _).symm)

private theorem affine {i j : Fin g} (a : Path (disk i hd 1) (disk j he 1)) :
    atStart a (meridian (disk j he) 1) = meridian (disk i hd) 1 := by
  apply angular_inj hd i
  rw [atStart_map,angular_m,angular_m,successive]
  exact independent (winding _) _ _ _

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

private theorem at_round (i j : Fin g)
    (a : Path (Complement.toRound g p L (disk i hd 1)) (Complement.toRound g p L (disk j he 1))) :
    atStart a (meridian ((Complement.toRound g p L).comp (disk j he)) 1) =
      meridian ((Complement.toRound g p L).comp (disk i hd)) 1 := by
  let f := Complement.toRound g p L
  let b := PathConnectedSpace.somePath (disk i hd 1) (disk j he 1)
  let E := (Complement.inclusionEquiv g p L _).symm.trans ((DiskMeridian.affineEquiv i d hd 1).symm.trans (winding 1))
  rw [independent E a (b.map f.continuous)]
  unfold meridian
  rw [onLoops_comp,onLoops_comp,←atStart_map]
  exact congrArg (onLoops f _) (affine hd he b)

private theorem replaceCircle {X : Type} [TopologicalSpace X] {a b c d : C(Circle,X)}
    (h : a=c) (k : b=d) (good : ∀ p : Path (c 1) (d 1), atStart p (meridian d 1) = meridian c 1) :
    ∀ p : Path (a 1) (b 1), atStart p (meridian b 1) = meridian a 1 := by
  subst c d; exact good

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  {k n : LongArc} (s : Cutoff k) (t : Cutoff n)

theorem coherent (i j : Fin g) (a : Path (Cutoff.oldTorus (coordinates i p L o v) s (1,1))
    (Cutoff.oldTorus (coordinates j p L o v) t (1,1))) :
    atStart a (Cutoff.oldMeridian (coordinates j p L o v) t) = Cutoff.oldMeridian (coordinates i p L o v) s := by
  rw [←oldCircle_signed,←oldCircle_signed]
  exact replaceCircle (DiskMeridian.curve_eq i p L o v s) (DiskMeridian.curve_eq j p L o v t)
    (at_round s.hd t.hd p L i j) a

variable (arcs : Fin g → LongArc)
private abbrev N (i : Fin g) := DiskHistory.next p L arcs o v [] (by simp) i (by simp)

/-- The same coherence for the actual first state of the geometric disk history. -/
theorem at_empty (i j : Fin g) (s : Cutoff (arcs i)) (t : Cutoff (arcs j))
    (a : Path (Cutoff.oldTorus (N p L o v arcs i) s (1,1)) (Cutoff.oldTorus (N p L o v arcs j) t (1,1))) :
    atStart a (Cutoff.oldMeridian (N p L o v arcs j) t) = Cutoff.oldMeridian (N p L o v arcs i) s :=
  coherent p L o v s t i j a

/-- A single marked cyclic coordinate reads every disk meridian as +1,
independently of its basing path and of the cutoff. -/
def initial (i : Fin g) (s : Cutoff (arcs i)) :
    Cutoff.OldGroup (N p L o v arcs i) s ≃* Zc := (DiskMeridian.marked i p L o v s).symm

theorem initial_all (i j : Fin g) (s : Cutoff (arcs i)) (t : Cutoff (arcs j))
    (a : Path (Cutoff.oldTorus (N p L o v arcs i) s (1,1)) (Cutoff.oldTorus (N p L o v arcs j) t (1,1))) :
    initial p L o v arcs i s (atStart a (Cutoff.oldMeridian (N p L o v arcs j) t)) = .ofAdd 1 := by
  rw [at_empty]
  exact (DiskMeridian.marked i p L o v s).symm_apply_eq.mpr (DiskMeridian.positive i p L o v s).symm

end EmbeddedSurfaces.Geometry.Seed.DiskInitialMark
