import SurfaceConcordance.StraightenInput
import Mathlib.Geometry.Manifold.Instances.Icc

/-! A boundary-relative embedding need not be presented with interior
control. A small convex change of its final coordinate gives that control.
This step is independent of the self-intersection calculation. -/
noncomputable section
namespace SurfaceConcordance
open Geometric Filter Topology Set
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S]
    (C : C(S × I,(X × AddCircle (1:ℝ)) × I))

def newClock (k : C(I × S × I,I)) (r : I) : C(S × I,(X × AddCircle (1:ℝ)) × I) :=
  ⟨fun u => ((C u).1,k (r,u)),C.continuous.fst.prodMk
    (k.continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- Category B. Openness of embeddings for compact source, specialized to
smooth families changing only one interval coordinate (Hirsch II.1.4). -/
axiom External.embedding_stability
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] (emb : IsCircleEmbedding C) (k : C(I × S × I,I))
    (smooth : ContMDiff ((𝓡∂ 1).prod (cyl 2)) (𝓡∂ 1) ∞ k)
    (start : ∀ u, k (0,u) = (C u).2) :
    ∀ᶠ r in 𝓝 (0 : I), IsCircleEmbedding (newClock C k r)

namespace Qiao
def tilt : C(I × S × I,I) where
  toFun w := Icc.convexComb (C w.2).2 w.2.2 w.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun w : I × S × I =>
      (1 - (w.1 : ℝ)) * ((C w.2).2 : ℝ) + (w.1 : ℝ) * (w.2.2 : ℝ))
    fun_prop

theorem smooth_tilt (emb : IsCircleEmbedding C) :
    ContMDiff ((𝓡∂ 1).prod (cyl 2)) (𝓡∂ 1) ∞ (tilt C) := by
  have clock : ContMDiff (cyl 2) (𝓡∂ 1) ∞ (fun u => (C u).2) := by
    intro u
    obtain ⟨v,_,hv,_⟩ := emb.2 u
    exact hv.snd
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨(tilt C).continuous,?_⟩
  have a : ContMDiff ((𝓡∂ 1).prod (cyl 2)) 𝓘(ℝ) ∞ (fun w : I × S × I => (w.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have b : ContMDiff ((𝓡∂ 1).prod (cyl 2)) 𝓘(ℝ) ∞ (fun w : I × S × I => ((C w.2).2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (clock.comp contMDiff_snd)
  have d : ContMDiff ((𝓡∂ 1).prod (cyl 2)) 𝓘(ℝ) ∞ (fun w : I × S × I => (w.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  have poly : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => (1-z.1)*z.2.1 + z.1*z.2.2) := by fun_prop
  exact poly.contMDiff.comp (a.prodMk_space (b.prodMk_space d))

theorem tilt_initial (u : S × I) : tilt C (0,u) = (C u).2 := Icc.convexComb_zero _ _

theorem tilt_fixed {u : S × I} (e : (C u).2 = u.2) (r : I) :
    newClock C (tilt C) r u = C u := by
  refine Prod.ext rfl ?_
  change Icc.convexComb (C u).2 u.2 r = (C u).2
  rw [e,Icc.convexComb_eq]

theorem tilted_boundary {r : I} (hr : 0 < r) (u : S × I) :
    ((newClock C (tilt C) r u).2 = 0 → u.2 = 0) ∧
    ((newClock C (tilt C) r u).2 = 1 → u.2 = 1) := by
  have hr' : 0 < (r : ℝ) := hr
  have h₀ := mul_nonneg (sub_nonneg.mpr r.property.2) (C u).2.property.1
  have h₁ := mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr (C u).2.property.2)
  constructor
  · intro h
    have he : (1 - (r:ℝ)) * ((C u).2 : ℝ) + r * (u.2:ℝ) = 0 := congrArg Subtype.val h
    by_contra n
    have h' : 0 < (u.2:ℝ) := lt_of_le_of_ne u.2.property.1 (fun he => n (Subtype.ext he.symm))
    linarith [mul_pos hr' h']
  · intro h
    have he : (1 - (r:ℝ)) * ((C u).2 : ℝ) + r * (u.2:ℝ) = 1 := congrArg Subtype.val h
    by_contra n
    have h' : (u.2:ℝ) < 1 := lt_of_le_of_ne u.2.property.2 (fun he => n (Subtype.ext he))
    linarith [mul_pos hr' (sub_pos.mpr h')]

theorem normalize {f g : C(S,X)} (emb : IsCircleEmbedding C)
    (bot : ∀ z, C (z,0) = ((f z,0),0)) (top : ∀ z, C (z,1) = ((g z,0),1)) :
    ∃ D, IsCircleConcordance f g D ∧ ContinuousMap.HomotopicRel C D (circleEnds S) := by
  have stable := External.embedding_stability C emb (tilt C) (smooth_tilt C emb) (tilt_initial C)
  haveI : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨r,he,hr⟩ := ((stable.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0:I) ∈ 𝓝[>] (0:I))).exists
  have fix (u : S × I) (hu : u ∈ circleEnds S) (s : I) : newClock C (tilt C) s u = C u := by
    apply tilt_fixed
    rcases u with ⟨z,t⟩
    rcases (show t = 0 ∨ t = 1 from hu) with rfl|rfl
    · exact congrArg Prod.snd (bot z)
    · exact congrArg Prod.snd (top z)
  have hz (z : S) := (fix (z,0) (Or.inl rfl) r).trans (bot z)
  have ho (z : S) := (fix (z,1) (Or.inr rfl) r).trans (top z)
  refine ⟨newClock C (tilt C) r,⟨he,hz,ho,?_,?_⟩,?_⟩
  · rintro ⟨z,t⟩
    exact ⟨(tilted_boundary C hr _).1,fun e => by
      change t = 0 at e; subst t; exact congrArg Prod.snd (hz z)⟩
  · rintro ⟨z,t⟩
    exact ⟨(tilted_boundary C hr _).2,fun e => by
      change t = 1 at e; subst t; exact congrArg Prod.snd (ho z)⟩
  · let a (s : I) := Icc.convexComb 0 r s
    have ca : Continuous a := by
      apply Continuous.subtype_mk
      change Continuous (fun s : I => (1 - (s:ℝ))*0 + (s:ℝ)*r)
      fun_prop
    refine ⟨{ toFun := fun w => newClock C (tilt C) (a w.1) w.2
              continuous_toFun := (C.continuous.fst.comp continuous_snd).prodMk
                ((tilt C).continuous.comp ((ca.comp continuous_fst).prodMk continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_
              prop' := fun s u hu => fix u hu (a s) }⟩
    · intro u
      rw [show a 0 = 0 from Icc.convexComb_zero _ _]
      exact Prod.ext rfl (tilt_initial C u)
    · intro u
      rw [show a 1 = r from Icc.convexComb_one _ _]
end Qiao
end SurfaceConcordance
