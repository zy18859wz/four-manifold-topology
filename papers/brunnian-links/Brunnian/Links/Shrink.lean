module

public import Brunnian.Links.Tubes
public import Brunnian.Geometry.Homotopy

/-!
# Radial shrinking of normal tubes

We use a separate radius on each component. Compactness gives positive
radii avoiding a prescribed closed set. The explicit path through parallel
boundaries supplies the homotopy needed to preserve the based meridians.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits
open scoped ContDiff

namespace Radial
open KnotUnits.Round

def shrink (t : ℝ) := scale t 1

variable {t : ℝ} {x : V}

theorem maps (ht : t ∈ Times) : MapsTo (shrink t) cap cap := by
  intro z hz
  refine ⟨scale_plane _ _ hz.1,?_,?_⟩
  · change u (scale t 1 z) ≤ 1
    rw [scale_u]
    exact (mul_le_of_le_one_right (sq_nonneg _) hz.2.1).trans
      (by nlinarith [ht.1,ht.2])
  · change v (scale t 1 z) = 1
    rw [scale_v,one_pow,one_mul]
    exact hz.2.2

theorem smooth (t : ℝ) : SmoothOn (shrink t) cap :=
  smooth_scale (a := fun _ => t) (b := fun _ => 1)
    (.of_contDiff contDiff_const) (.of_contDiff contDiff_const)

theorem emb (hp : 0 < t) (hle : t ≤ 1) : IsEmb (shrink t) cap cap := by
  refine ⟨maps ⟨hp.le,hle⟩,smooth t,shrink t⁻¹,?_,?_⟩
  · intro z _
    simp [shrink,scale_scale,hp.ne']
  · exact smooth_scale (a := fun _ => t⁻¹) (b := fun _ => 1)
      (.of_contDiff contDiff_const) (.of_contDiff contDiff_const)

theorem continuous : Continuous (fun z : ℝ × V => shrink z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < 2 <;> simp [shrink,scale,h] <;> fun_prop

theorem belt_fixed (t : ℝ) (h : x ∈ belt) : shrink t x = x := by
  funext i
  by_cases a : i.val < 2
  · have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> simp [scale,shrink,h.2.1,h.2.2]
  simp [scale,shrink,a]

theorem zero_belt (hx : x ∈ cap) : shrink 0 x ∈ belt := by
  exact ⟨maps (left_mem_Icc.mpr zero_le_one) hx,by simp [shrink,scale]⟩

theorem parallel (ht : t ∈ Times) (hp : 0 < t) (hx : x ∈ seam) :
    shrink t x ∈ cap \ belt := by
  refine ⟨maps ht (seam_subset_cap hx),fun h => ?_⟩
  have hz : u (shrink t x) = 0 := by simp [u,squareSum02,h.2.1,h.2.2]
  rw [shrink,scale_u,show u x = 1 from hx.2.1,mul_one] at hz
  exact (sq_pos_of_pos hp).ne' hz

theorem radius {X C : Region} {a : V → V} (s : LinkShapes) (ha : IsEmb a cap X)
    (hC : IsClosed C) (h : Disjoint (a '' belt) C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Disjoint ((a ∘ shrink t) '' cap) C := by
  let f := fun z : ℝ × V => a (shrink z.1 z.2)
  have hf : ContinuousOn f (Times ×ˢ cap) :=
    ha.smooth.continuousOn.comp continuous.continuousOn (fun _ hz => maps hz.1 hz.2)
  obtain ⟨O,ho,he⟩ := continuousOn_iff'.mp hf Cᶜ hC.isOpen_compl
  have z : {(0:ℝ)} ×ˢ cap ⊆ O := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    exact (he.le ⟨disjoint_left.mp h ⟨_,zero_belt hx,rfl⟩,
      left_mem_Icc.mpr zero_le_one,hx⟩).1
  obtain ⟨I,W,hI,_,hi,hw,hn⟩ := generalized_tube_lemma isCompact_singleton s.capCompact ho z
  obtain ⟨ε,hε,heps⟩ := Metric.isOpen_iff.mp hI 0 (hi (mem_singleton _))
  let r := min (ε / 2) 1
  have rp : 0 < r := lt_min (by positivity) zero_lt_one
  have rl : r ≤ 1 := min_le_right _ _
  have ri : r ∈ I := by
    apply heps
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rp]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨r,rp,rl,disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hc
  exact (he.ge (show (r,x) ∈ O ∩ (Times ×ˢ cap) from
    ⟨hn ⟨ri,hw hx⟩,⟨rp.le,rl⟩,hx⟩)).1 hc

end Radial

namespace LinkData

variable {ι : Type} (D : LinkData ι) (i : ι)

theorem punctured {x : V} (hx : x ∈ cap \ belt) : D.u i x ∈ D.O.pts := by
  rw [D.Opts]
  refine ⟨D.tubes.maps i hx.1,?_⟩
  intro h
  obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp h
  by_cases a : j = i
  · subst j
    exact hx.2 ((D.tubes.emb i).inj (belt_subset_cap hy) hx.1 he ▸ hy)
  exact disjoint_left.mp (D.tubes.disjoint a) ⟨y,hy.1,he⟩ ⟨x,hx.1,rfl⟩

theorem parallel_meridian {x : D.O.π} (h : Meridian D.O (D.u i) x)
    {t : ℝ} (hp : 0 < t) (hl : t ≤ 1) : Meridian D.O (D.u i ∘ Radial.shrink t) x := by
  obtain ⟨B,j,e,hB,hj,rfl⟩ := h
  let r := fun a : unitInterval => (1 - a.val) + a.val*t
  have rp (a : unitInterval) : 0 < r a := by
    dsimp [r]
    nlinarith [a.property.1,a.property.2]
  have rt (a : unitInterval) : r a ∈ Times :=
    ⟨(rp a).le,by dsimp [r]; nlinarith [a.property.1]⟩
  have mk (a : unitInterval) (z : B.pts) :
      D.u i (Radial.shrink (r a) z.val) ∈ D.O.pts :=
    D.punctured i (Radial.parallel (rt a) (rp a) (hB.le z.property))
  have g : IsEmb (D.u i ∘ Radial.shrink t) B.pts D.O.pts :=
    ((D.tubes.emb i).comp (Radial.emb hp hl)).restrict (hB.le.trans seam_subset_cap)
      (fun _ hz => D.punctured i (Radial.parallel ⟨hp.le,hl⟩ hp (hB.le hz)))
  have ht : j.emb.map.Homotopic g.map := by
    refine ⟨⟨⟨fun z => ⟨_,mk z.1 z.2⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      have h1 : Continuous (fun z : unitInterval × B.pts => (r z.1,z.2.val)) := by
        dsimp [r]
        fun_prop
      exact (D.tubes.emb i).smooth.continuousOn.comp_continuous (Radial.continuous.comp h1)
        (fun z => (Radial.parallel (rt z.1) (rp z.1) (hB.le z.2.property)).1)
    · intro z
      apply Subtype.ext
      change D.u i (Radial.shrink (r 0) z.val) = j.f z.val
      rw [hj (hB.le z.property)]
      simp [r,Radial.shrink]
    · intro z
      apply Subtype.ext
      change D.u i (Radial.shrink (r 1) z.val) = D.u i (Radial.shrink t z.val)
      simp [r]
  exact ⟨B,⟨_,j.π,g,j.induced.homotopic j.emb g ht⟩,e,hB,fun _ _ => rfl,rfl⟩

end LinkData
end Brunnian
