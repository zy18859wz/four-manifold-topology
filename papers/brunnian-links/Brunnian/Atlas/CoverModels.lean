module

public import Brunnian.Atlas.CoverTransfer

/-!
# Realizing and recovering a smooth four-dimensional cover

The embedded data include a basing of the induced map and arbitrary
values outside the manifold. Forgetting those choices gives precisely
the set of smooth projections in the given atlases.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function

/-- Embedded projections are compared on their common source. -/
def sameProjection (X Y : Four) : Setoid (Cover X Y) where
  r p q := EqOn p.f q.f X.pts
  iseqv := ⟨fun _ _ _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

theorem Atlas.Covering.ext {n m : ℕ} {A : Atlas n E} {B : Atlas m F}
    {p q : A.Covering B} (h : ∀ x, p.f x = q.f x) : p = q := by
  have he : p.f = q.f := ContinuousMap.ext h
  cases p
  cases q
  congr

namespace Realization
variable {A : Atlas 4 E} {B : Atlas 4 F}
    (P : Realization A) (Q : Realization B) (p : A.Covering B)
    (q r : Cover P.body Q.body) {d : ℕ}

def realizeCover : Cover P.body Q.body := by
  have h := P.express_apply Q p.f
  have hm := P.maps_of_square Q h
  have hc := (P.coveringMap_iff Q h hm).mp p.cover
  have hl := (P.localDiff_iff Q h).mp p.localDiff
  have hi := Induces.exists_of_continuous P.body Q.body hl.smooth.continuousOn hm
  exact ⟨_,hi.choose,hi.choose_spec,hm,(P.onto_iff Q h).mp p.onto,hc,hl⟩

theorem realizeCover_apply (x : E) :
    (P.realizeCover Q p).f (P.point x) = Q.point (p.f x) :=
  P.express_apply Q p.f x

def recoverCover : A.Covering B := by
  let f : C(E,F) := ⟨Q.identify ∘ q.maps.restrict q.f P.body.pts Q.body.pts ∘ P.identify.symm,
    Q.identify.continuous.comp (q.cover.continuous.comp P.identify.symm.continuous)⟩
  have h (x : E) : q.f (P.point x) = Q.point (f x) := by
    unfold point
    simp only [f,ContinuousMap.coe_mk,comp_apply,Homeomorph.symm_apply_apply]
    rfl
  exact ⟨f,(P.onto_iff Q h).mpr q.onto,(P.coveringMap_iff Q h q.maps).mpr q.cover,
    (P.localDiff_iff Q h).mpr q.localDiff⟩

theorem recoverCover_apply (x : E) :
    q.f (P.point x) = Q.point ((P.recoverCover Q q).f x) := by
  unfold recoverCover point
  simp only [ContinuousMap.coe_mk,comp_apply,Homeomorph.symm_apply_apply]
  rfl

@[simp] theorem recover_realizeCover : P.recoverCover Q (P.realizeCover Q p) = p := by
  apply Atlas.Covering.ext
  intro x
  apply Q.inj
  rw [← P.recoverCover_apply,P.realizeCover_apply]

theorem realize_recoverCover : EqOn (P.realizeCover Q (P.recoverCover Q q)).f q.f P.body.pts := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := P.full.ge hy
  rw [P.realizeCover_apply,← P.recoverCover_apply]

theorem recoverCover_eq_iff :
    P.recoverCover Q q = P.recoverCover Q r ↔ EqOn q.f r.f P.body.pts := by
  constructor
  · intro he y hy
    obtain ⟨x,_,rfl⟩ := P.full.ge hy
    rw [P.recoverCover_apply,P.recoverCover_apply,he]
  · intro he
    apply Atlas.Covering.ext
    intro x
    apply Q.inj
    rw [← P.recoverCover_apply,← P.recoverCover_apply,he (P.mem x)]

def coverEquiv : A.Covering B ≃ Quotient (sameProjection P.body Q.body) where
  toFun p := Quotient.mk _ (P.realizeCover Q p)
  invFun := Quotient.lift (P.recoverCover Q) (fun q r => (P.recoverCover_eq_iff Q q r).mpr)
  left_inv := P.recover_realizeCover Q
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ q => exact Quotient.sound (P.realize_recoverCover Q q)

theorem degree_square (h : ∀ x, q.f (P.point x) = Q.point (p.f x)) :
    p.Degree d ↔ q.Degree d := by
  rw [P.degree_iff Q p h]
  exact ⟨fun hd y => hd y y.property,fun hd y hy => hd ⟨y,hy⟩⟩

theorem realizeCover_degree : (P.realizeCover Q p).Degree d ↔ p.Degree d :=
  (P.degree_square Q p _ (P.realizeCover_apply Q p)).symm

theorem recoverCover_degree : (P.recoverCover Q q).Degree d ↔ q.Degree d :=
  P.degree_square Q _ q (P.recoverCover_apply Q q)

theorem finite_square (h : ∀ x, q.f (P.point x) = Q.point (p.f x)) :
    p.FinitelySheeted ↔ q.FinitelySheeted :=
  exists_congr (fun _ => P.degree_square Q p q h)

theorem cover_loops (h : ∀ x, q.f (P.point x) = Q.point (p.f x)) (x : E) :
    Matched (p.π x) q.π := by
  let g : C(P.body.pts,Q.body.pts) := ⟨q.maps.restrict _ _ _,q.cover.continuous⟩
  refine (Matched.square P.identify.symm Q.identify.symm p.f g
    (fun y => Subtype.ext (h y).symm) x P.body.base).trans ?_
  exact Matched.induced g (fun _ => rfl) q.induced

theorem realizeCover_loops (x : E) : Matched (p.π x) (P.realizeCover Q p).π :=
  P.cover_loops Q p _ (P.realizeCover_apply Q p) x

theorem recoverCover_loops (x : E) : Matched ((P.recoverCover Q q).π x) q.π :=
  P.cover_loops Q _ q (P.recoverCover_apply Q q) x

end Realization
end Brunnian.Classifying
