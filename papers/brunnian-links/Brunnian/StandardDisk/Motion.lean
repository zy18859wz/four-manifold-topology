module

public import Brunnian.StandardDisk.Track

/-!
# Relative ambient motions of closed balls

A motion consists of homeomorphisms at each time, with joint continuity
of both evaluations. Smooth motions have local smooth extensions in
time and space up to every face of the product.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function

structure AmbientMotion (s : Bool) (n : ℕ) where
  atTime : unitInterval → B n ≃ₜ B n
  start : ∀ x, atTime 0 x = x
  continuous : Continuous (fun z : unitInterval × B n => atTime z.1 z.2)
  continuous_inv : Continuous (fun z : unitInterval × B n => (atTime z.1).symm z.2)
  smooth : s = true → JointSmooth (fun z => atTime z.1 z.2)
  smooth_inv : s = true → JointSmooth (fun z => (atTime z.1).symm z.2)

abbrev TopologicalMotion := AmbientMotion false
abbrev SmoothMotion := AmbientMotion true

variable {n : ℕ} {s : Bool} {R : Set (B n)} {ι : Type}

def AmbientMotion.Fixes (J : AmbientMotion s n) (R : Set (B n)) : Prop :=
  ∀ t, ∀ x ∈ R, J.atTime t x = x

theorem AmbientMotion.diffeomorphism (J : SmoothMotion n) (t : unitInterval) :
    Diffeomorphism (J.atTime t) :=
  ⟨(J.smooth rfl).slice t,(J.smooth_inv rfl).slice t⟩

theorem recover (hn : n ≤ 10) (H : Motion s (disk n) (point '' R)) :
    ∃ J : AmbientMotion s n, J.Fixes R ∧
      Traces H.F (fun z => J.atTime z.1 z.2) ∧
      Traces H.G (fun z => (J.atTime z.1).symm z.2) := by
  obtain ⟨f,ha⟩ := recover_track hn H.forward
  obtain ⟨g,hb⟩ := recover_track hn H.backward
  obtain ⟨cf,sf⟩ := (ha.track_iff hn).mp H.forward
  obtain ⟨cg,sg⟩ := (hb.track_iff hn).mp H.backward
  let e (t : Times) : B n ≃ₜ B n :=
    ⟨⟨fun x => f (t,x),fun x => g (t,x),(ha.left_iff hb hn).mpr H.left t,
      (hb.left_iff ha hn).mpr H.right t⟩,
      cf.comp (continuous_const.prodMk continuous_id),
      cg.comp (continuous_const.prodMk continuous_id)⟩
  have start (x : B n) : e 0 x = x := by
    have eq := (ha 0 x).symm.trans (H.start _ (point_mem hn x))
    exact point_inj hn (congrArg Prod.snd eq)
  refine ⟨⟨e,start,cf,cg,sf,sg⟩,?_,ha,hb⟩
  intro t x hx
  have eq := (ha t x).symm.trans (H.fixed _ t.property _ (mem_image_of_mem _ hx))
  exact point_inj hn (congrArg Prod.snd eq)

theorem realize (hn : n ≤ 10) (J : AmbientMotion s n) (fix : J.Fixes R) :
    ∃ H : Motion s (disk n) (point '' R),
      Traces H.F (fun z => J.atTime z.1 z.2) ∧
      Traces H.G (fun z => (J.atTime z.1).symm z.2) := by
  have ha := express_traces hn (fun z => J.atTime z.1 z.2)
  have hb := express_traces hn (fun z => (J.atTime z.1).symm z.2)
  refine ⟨⟨_,_,(ha.track_iff hn).mpr ⟨J.continuous,J.smooth⟩,
    (hb.track_iff hn).mpr ⟨J.continuous_inv,J.smooth_inv⟩,
    (ha.left_iff hb hn).mp (fun t => (J.atTime t).symm_apply_apply),
    (hb.left_iff ha hn).mp (fun t => (J.atTime t).apply_symm_apply),?_,?_⟩,ha,hb⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := (full hn).ge hy
    exact (ha 0 x).trans (Prod.ext rfl (congrArg point (J.start x)))
  · rintro t ht _ ⟨x,hx,rfl⟩
    exact (ha ⟨t,ht⟩ x).trans (Prod.ext rfl (congrArg point (fix ⟨t,ht⟩ x hx)))

/-- A labelled ambient isotopy relative to a prescribed subset. -/
def Isotopic (s : Bool) (R : Set (B n)) (L K : ι → Set (B n)) : Prop :=
  ∃ J : AmbientMotion s n, J.Fixes R ∧ ∀ i, J.atTime 1 '' L i = K i

theorem isotopic_iff (hn : n ≤ 10) (R : Set (B n)) (L K : ι → Set (B n)) :
    Isotopic s R L K ↔ Brunnian.Isotopic s (disk n) (point '' R) (marks L) (marks K) := by
  constructor
  · rintro ⟨J,fix,h⟩
    obtain ⟨H,hf,_⟩ := realize hn J fix
    have eq (x : B n) : H.last (point x) = point (J.atTime 1 x) := congrArg Prod.snd (hf 1 x)
    exact ⟨H,fun i => (mark_iff hn eq _ _).mp (h i)⟩
  · rintro ⟨H,h⟩
    obtain ⟨J,fix,hf,_⟩ := recover hn H
    have eq (x : B n) : H.last (point x) = point (J.atTime 1 x) := congrArg Prod.snd (hf 1 x)
    exact ⟨J,fix,fun i => (mark_iff hn eq _ _).mpr (h i)⟩

theorem relative_iff (hn : n < 10) (L K : ι → Set (B (n+1))) :
    Isotopic s (face (n+1)) L K ↔
      Brunnian.Isotopic s (disk (n+1)) (sphere n) (marks L) (marks K) := by
  rw [isotopic_iff hn,face_image hn]

theorem Isotopic.pair {L K : ι → Set (B n)} (h : Isotopic true R L K) : PairDiff L K := by
  obtain ⟨J,_,hJ⟩ := h
  refine ⟨J.atTime 1,J.diffeomorphism 1,?_⟩
  rw [image_iUnion]
  exact iUnion_congr hJ

end Brunnian.StandardDisk
