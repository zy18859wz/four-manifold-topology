import SurfaceConcordance.BlockDouble
import SurfaceConcordance.GraphBuildTorus

/-! Product coordinates over all points outside the open gluing annulus.
Adapt the earlier column construction from the connecting annulus. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

theorem agree_outer (a : ↥restA) : left (restMap a) 1 = right (restMap a) 1 :=
  duplicate.joined ⟨attach.L (restMap a,1),.inr (.inl ⟨(restMap a,1),
    ⟨a.property,rfl⟩,rfl⟩)⟩

def orbit (a : ↥restA) (r : ℝ) : N :=
  if r ≤ 1/2 then left (restMap a) (clip (2*r))
  else if r ≤ 1 then right (restMap a) (clip (2-2*r)) else left (restMap a) (clip (2*r-2))

theorem orbit_cont : Continuous (fun z : ↥restA × ℝ => orbit z.1 z.2) := by
  have l (f : ↥restA × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => left (restMap z.1) (clip (f z))) :=
    includeQ.continuous.comp ((restMap.continuous.comp continuous_fst).prodMk (clip_cont.comp hf))
  have r : Continuous (fun z : ↥restA × ℝ => right (restMap z.1) (clip (2-2*z.2))) :=
    duplicate.R.continuous.comp (attach.L.continuous.comp
      ((restMap.continuous.comp continuous_fst).prodMk (clip_cont.comp (by fun_prop))))
  unfold orbit
  apply Continuous.if_le (l _ (by fun_prop)) _ continuous_snd continuous_const
  · rintro ⟨a,t⟩ (ht : t = 1/2)
    subst t
    norm_num [clip,projIcc]
    exact agree_outer a
  · apply Continuous.if_le r (l _ (by fun_prop)) continuous_snd continuous_const
    rintro ⟨a,t⟩ (ht : t = 1)
    subst t
    norm_num [clip,projIcc]
    exact (agree_low _).symm

theorem read_orbit (a : ↥restA) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (3/2)) :
    vertical (orbit a r) = ang r := by
  unfold orbit
  split_ifs with h k
  · change ang ((clip (2*r):ℝ)/2) = ang r
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),show 2*r/2 = r by ring]
  · change -(((clip (2-2*r):ℝ)/2:ℝ):Cycle) = (r:Cycle)
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),← AddCircle.coe_neg,
      show -((2-2*r)/2) = (↑(-1:ℤ):ℝ)+r by push_cast; ring,Klein.int_shift]
  · change (((clip (2*r-2):ℝ)/2:ℝ):Cycle) = (r:Cycle)
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),
      show (2*r-2)/2 = (↑(-1:ℤ):ℝ)+r by push_cast; ring,Klein.int_shift]

theorem fold_orbit (a : ↥restA) (r : ℝ) : ∃ t, fold (orbit a r) = attach.L (restMap a,t) := by
  unfold orbit
  split_ifs <;> exact ⟨_,rfl⟩

def rotateI : C(ℝ,C(↥restA,N)) :=
  (⟨fun z : ℝ × ↥restA => orbit z.2 z.1,orbit_cont.comp continuous_swap⟩ : C(ℝ × ↥restA,N)).curry

theorem rotateI_closed : rotateI 0 = rotateI 1 := by
  apply ContinuousMap.ext
  intro a
  change orbit a 0 = orbit a 1
  norm_num [orbit,clip,projIcc]
  exact agree_low _

def rotateICircle : C(Cycle,C(↥restA,N)) :=
  ⟨_,AddCircle.liftIco_zero_continuous rotateI_closed rotateI.continuous.continuousOn⟩

def fiber : C(↥restA × Cycle,N) :=
  ⟨fun z => rotateICircle z.2 z.1,rotateICircle.uncurry.continuous.comp continuous_swap⟩

theorem fiber_eq (a : ↥restA) (u : Cycle) : fiber (a,u) = orbit a (rep u) := rfl
theorem fiber_fold (a : ↥restA) (u : Cycle) : ∃ t, fold (fiber (a,u)) = attach.L (restMap a,t) :=
  fold_orbit a (rep u)
theorem fiber_read (a : ↥restA) (u : Cycle) : vertical (fiber (a,u)) = u := by
  rw [fiber_eq,read_orbit _ (by constructor <;> linarith [(rep_range u).1,(rep_range u).2])]
  exact AddCircle.coe_equivIco

theorem fiber_closed : IsClosedEmbedding fiber := by
  apply fiber.continuous.isClosedEmbedding
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  obtain ⟨t,h⟩ := fiber_fold a u
  obtain ⟨r,k⟩ := fiber_fold b v
  have q := attach.inj_left (h.symm.trans ((congrArg fold e).trans k))
  exact Prod.ext ((show Function.Injective restMap from Subtype.val_injective) (congrArg (fun z : Q => z.1) q))
    ((fiber_read a u).symm.trans ((congrArg vertical e).trans (fiber_read b v)))

theorem fiber_period (a : ↥restA) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    fiber (a,ang r) = orbit a r := by
  rw [fiber_eq]
  have h : rep (ang r) = r := AddCircle.equivIco_coe_of_mem (by rw [zero_add]; exact hr)
  rw [h]

theorem fiber_left (a : ↥restA) (t : I) :
    fiber (a,ang ((t:ℝ)/2)) = left (restMap a) t := by
  have h : (t:ℝ)/2 ≤ 1/2 := by linarith [t.property.2]
  rw [fiber_period a (by constructor <;> linarith [t.property.1]),orbit,ite_eq_left h]
  have e : clip (2*((t:ℝ)/2)) = t := by
    rw [show 2*((t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]

theorem fiber_right (a : ↥restA) (t : I) : ∃ u, fiber (a,u) = right (restMap a) t := by
  rcases t.property.1.eq_or_lt with ht|ht
  · have h : t = 0 := Subtype.ext ht.symm
    rw [h,← agree_low]
    exact ⟨_,fiber_left a 0⟩
  rcases t.property.2.eq_or_lt with kt|kt
  · have h : t = 1 := Subtype.ext kt
    rw [h,← agree_outer]
    exact ⟨_,fiber_left a 1⟩
  refine ⟨ang (1-(t:ℝ)/2),?_⟩
  rw [fiber_period a (by constructor <;> linarith),orbit,
    ite_eq_right (by linarith : ¬1-(t:ℝ)/2 ≤ 1/2),ite_eq_left (by linarith : 1-(t:ℝ)/2 ≤ 1)]
  have e : clip (2-2*(1-(t:ℝ)/2)) = t := by
    rw [show 2-2*(1-(t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]


theorem fiber_full (a : ↥restA) (x : N) (t : I)
    (h : fold x = attach.L (restMap a,t)) : ∃ u, fiber (a,u) = x := by
  have hx : x ∈ range duplicate.L ∪ range duplicate.R := duplicate.exhaust.symm ▸ mem_univ x
  rcases hx with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · change p = _ at h
    subst p
    exact ⟨_,fiber_left a t⟩
  · change p = _ at h
    subst p
    exact fiber_right a t
end Cut
end SurfaceConcordance.GraphBuild
