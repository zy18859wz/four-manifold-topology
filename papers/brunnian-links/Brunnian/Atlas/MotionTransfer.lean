module

public import Brunnian.Atlas.MotionCore

/-!
# Moving between atlas and embedded motions

A motion in the atlas determines an embedded motion. In the reverse
direction only the values on the product with the manifold matter.
The maps are exactly inverse after identifying formulas that agree
on that product.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function

/-- Two ambient formulas trace the same motion on the manifold. -/
def sameTrack (s : Bool) (X R : Region) : Setoid (Brunnian.Motion s X R) where
  r H K := EqOn H.F K.F (TrackSpace X)
  iseqv := ⟨fun _ _ _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

namespace Realization
variable {n : ℕ} {E : Type} [TopologicalSpace E]
    {A : Atlas n E} (P : Realization A) {s : Bool} {R : Set E}
    {f g : Times × E → Times × E} {a b : ℝ × V → ℝ × V}

theorem track_left_iff (hf : ∀ z, a (P.trackPoint z) = P.trackPoint (f z))
    (hg : ∀ z, b (P.trackPoint z) = P.trackPoint (g z)) :
    LeftInverse g f ↔ LeftInvOn b a (TrackSpace P.body.pts) := by
  constructor
  · intro h y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [hf,hg,h z]
  · intro h z
    have e := h (P.track_mem z)
    rw [hf,hg] at e
    exact P.track_embedding.injective e

theorem track_start_iff (hf : ∀ z, a (P.trackPoint z) = P.trackPoint (f z)) :
    (∀ x, f (0,x) = (0,x)) ↔ (∀ y ∈ P.body.pts, a (0,y) = (0,y)) := by
  constructor
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := P.full.ge hy
    exact (hf (0,x)).trans (congrArg P.trackPoint (h x))
  · intro h x
    apply P.track_embedding.injective
    rw [← hf]
    exact h _ (P.mem _)

theorem track_fixed_iff (R : Set E) (hf : ∀ z, a (P.trackPoint z) = P.trackPoint (f z)) :
    (∀ t, ∀ x ∈ R, f (t,x) = (t,x)) ↔
      (∀ t ∈ Times, ∀ y ∈ P.point '' R, a (t,y) = (t,y)) := by
  constructor
  · rintro h t ht _ ⟨x,hx,rfl⟩
    exact (hf (⟨t,ht⟩,x)).trans (congrArg P.trackPoint (h _ x hx))
  · intro h t x hx
    apply P.track_embedding.injective
    rw [← hf]
    exact h _ t.property _ (mem_image_of_mem _ hx)

def expressTrack (f : Times × E → Times × E) : ℝ × V → ℝ × V :=
  extend P.trackPoint (P.trackPoint ∘ f) id

theorem expressTrack_apply (f : Times × E → Times × E) (z : Times × E) :
    P.expressTrack f (P.trackPoint z) = P.trackPoint (f z) :=
  P.track_embedding.injective.extend_apply _ _ _

def realizeMotion (H : A.Motion s R) : Brunnian.Motion s P.body.pts (P.point '' R) where
  F := P.expressTrack H.F
  G := P.expressTrack H.G
  forward := (P.trackMap_iff (P.expressTrack_apply H.F)).mp H.forward
  backward := (P.trackMap_iff (P.expressTrack_apply H.G)).mp H.backward
  left := (P.track_left_iff (P.expressTrack_apply H.F) (P.expressTrack_apply H.G)).mp H.left
  right := (P.track_left_iff (P.expressTrack_apply H.G) (P.expressTrack_apply H.F)).mp H.right
  start := (P.track_start_iff (P.expressTrack_apply H.F)).mp H.start
  fixed := (P.track_fixed_iff R (P.expressTrack_apply H.F)).mp H.fixed

def recoverTrack (ha : MapsTo a (TrackSpace P.body.pts) (TrackSpace P.body.pts))
    (z : Times × E) : Times × E :=
  (P.track_full.ge (ha (P.track_mem z))).choose

theorem recoverTrack_apply (ha : MapsTo a (TrackSpace P.body.pts) (TrackSpace P.body.pts))
    (z : Times × E) : a (P.trackPoint z) = P.trackPoint (P.recoverTrack ha z) :=
  (P.track_full.ge (ha (P.track_mem z))).choose_spec.2.symm

def recoverMotion (J : Brunnian.Motion s P.body.pts (P.point '' R)) : A.Motion s R := by
  have u := P.recoverTrack_apply J.forward.maps
  have v := P.recoverTrack_apply J.backward.maps
  exact ⟨_,_,(P.trackMap_iff u).mpr J.forward,(P.trackMap_iff v).mpr J.backward,
    (P.track_left_iff u v).mpr J.left,(P.track_left_iff v u).mpr J.right,
    (P.track_start_iff u).mpr J.start,(P.track_fixed_iff R u).mpr J.fixed⟩

variable (H : A.Motion s R) (J K : Brunnian.Motion s P.body.pts (P.point '' R))

theorem realize_forward (z : Times × E) :
    (P.realizeMotion H).F (P.trackPoint z) = P.trackPoint (H.F z) :=
  P.expressTrack_apply H.F z

theorem realize_backward (z : Times × E) :
    (P.realizeMotion H).G (P.trackPoint z) = P.trackPoint (H.G z) :=
  P.expressTrack_apply H.G z

theorem recover_forward (z : Times × E) :
    J.F (P.trackPoint z) = P.trackPoint ((P.recoverMotion J).F z) :=
  P.recoverTrack_apply J.forward.maps z

theorem recover_backward (z : Times × E) :
    J.G (P.trackPoint z) = P.trackPoint ((P.recoverMotion J).G z) :=
  P.recoverTrack_apply J.backward.maps z

theorem realize_last (x : E) : (P.realizeMotion H).last (P.point x) = P.point (H.last x) :=
  congrArg Prod.snd (P.realize_forward H (1,x))

theorem recover_last (x : E) : J.last (P.point x) = P.point ((P.recoverMotion J).last x) :=
  congrArg Prod.snd (P.recover_forward J (1,x))

@[simp] theorem recover_realize : P.recoverMotion (P.realizeMotion H) = H := by
  apply Atlas.Motion.ext
  intro z
  apply P.track_embedding.injective
  rw [← P.recover_forward,P.realize_forward]

theorem realize_recover :
    EqOn (P.realizeMotion (P.recoverMotion J)).F J.F (TrackSpace P.body.pts) ∧
    EqOn (P.realizeMotion (P.recoverMotion J)).G J.G (TrackSpace P.body.pts) := by
  constructor
  · intro y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [P.realize_forward,← P.recover_forward]
  · intro y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [P.realize_backward,← P.recover_backward]

theorem recoverMotion_eq_iff :
    P.recoverMotion J = P.recoverMotion K ↔ EqOn J.F K.F (TrackSpace P.body.pts) := by
  constructor
  · intro h y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [P.recover_forward,P.recover_forward,h]
  · intro h
    apply Atlas.Motion.ext
    intro z
    apply P.track_embedding.injective
    rw [← P.recover_forward,← P.recover_forward,h (P.track_mem z)]

/-- The only ambiguity in realizing an isotopy is the off-domain formula. -/
def motionEquiv (s : Bool) (R : Set E) :
    A.Motion s R ≃ Quotient (sameTrack s P.body.pts (P.point '' R)) where
  toFun H := Quotient.mk _ (P.realizeMotion H)
  invFun := Quotient.lift P.recoverMotion (fun J K => (P.recoverMotion_eq_iff J K).mpr)
  left_inv := P.recover_realize
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ J => exact Quotient.sound (P.realize_recover J).1

variable (Q : Realization A)

/-- Re-express a given relative motion in a second realization. -/
def changeMotion : Brunnian.Motion s Q.body.pts (Q.point '' R) :=
  Q.realizeMotion (P.recoverMotion J)

/-- Both tracks commute with the fixed change of realization at all times. -/
theorem changeMotion_tracks :
    EqOn ((P.changeMotion J Q).F ∘ timeLift (P.express Q id))
      (timeLift (P.express Q id) ∘ J.F) (TrackSpace P.body.pts) ∧
    EqOn ((P.changeMotion J Q).G ∘ timeLift (P.express Q id))
      (timeLift (P.express Q id) ∘ J.G) (TrackSpace P.body.pts) := by
  have e (z : Times × E) : timeLift (P.express Q id) (P.trackPoint z) = Q.trackPoint z :=
    Prod.ext rfl (P.express_apply Q id z.2)
  constructor
  · intro y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [comp_apply,comp_apply,e,changeMotion,Q.realize_forward,P.recover_forward,e]
  · intro y hy
    obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
    rw [comp_apply,comp_apply,e,changeMotion,Q.realize_backward,P.recover_backward,e]

end Realization
end Brunnian.Classifying
