import SurfaceConcordance.GraphSixReserve
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The reserved point has a full open product chart inside the closed
reserve, taking precisely its equatorial plane onto the surface there. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Set Topology Filter Metric
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

theorem parametrise_near {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph X E)
    (x : X) (hx : x ∈ e.source) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ j : C(E,X), IsOpenEmbedding j ∧ j 0 = x ∧ range j ⊆ V := by
  have h : e.target ∩ e.symm ⁻¹' interior V ∈ 𝓝 (e x) :=
    (e.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨e.map_source hx,by
      rw [mem_preimage,e.left_inv hx]
      exact mem_interior_iff_mem_nhds.mpr hv⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let b : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (e x) r
  have hsub (z : E) : b z ∈ e.target ∩ e.symm ⁻¹' interior V := by
    apply sub
    rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
    exact b.map_source (by simp [b])
  let j := b.trans e.symm
  have hj : j.source = univ := by
    apply eq_univ_of_forall
    intro z
    exact ⟨by simp [b],(hsub z).1⟩
  refine ⟨⟨j,(j.isOpenEmbedding hj).continuous⟩,j.isOpenEmbedding hj,?_,?_⟩
  · change e.symm (OpenPartialHomeomorph.univBall (e x) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero,e.left_inv hx]
  · rintro _ ⟨z,rfl⟩
    exact interior_subset ((hsub z).2)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {f : C(S,X)} {Z : Set X} {s : S}

theorem HasBicollar.reserve_chart [ChartedSpace (Euc 2) S] (col : HasBicollar f)
    (hs : f s ∈ interior Z) :
    ∃ (i : C(Euc 2,S)) (j : C(Euc 2 × ℝ,X)), IsOpenEmbedding i ∧ IsOpenEmbedding j ∧
      i 0 = s ∧ j 0 = f s ∧ range j ⊆ interior Z ∧
      (∀ x, j (x,0) = f (i x)) ∧ j ⁻¹' range f = univ ×ˢ ({0} : Set ℝ) := by
  obtain ⟨U,ou,h,b,hb,eq⟩ := col
  let u : ↥U := ⟨0,h⟩
  have m : b ⁻¹' interior Z ∈ 𝓝 (s,u) :=
    (isOpen_interior.preimage b.continuous).mem_nhds (by
      change b (s,⟨0,h⟩) ∈ interior Z
      rw [eq]
      exact hs)
  obtain ⟨V,hv,W,hw,sub⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨i,hi,i0,iv⟩ := parametrise_near (chartAt (Euc 2) s) s (mem_chart_source _ _) hv
  letI : Nonempty ↥U := ⟨u⟩
  obtain ⟨k,hk,k0,kw⟩ := parametrise_near
    (ou.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) u (by simp) hw
  let j := b ∘ Prod.map i k
  have hj : IsOpenEmbedding j := hb.comp (hi.prodMap hk)
  have center (x : Euc 2) : j (x,0) = f (i x) := by
    change b (i x,k 0) = _
    rw [k0]
    exact eq _
  refine ⟨i,⟨j,hj.continuous⟩,hi,hj,i0,(center 0).trans (congrArg f i0),?_,center,?_⟩
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    exact sub (a:=(i x,k t)) ⟨iv ⟨x,rfl⟩,kw ⟨t,rfl⟩⟩
  · ext ⟨x,t⟩
    constructor
    · rintro ⟨z,e⟩
      have q : (z,u) = (i x,k t) := hb.injective ((eq z).trans e)
      exact ⟨mem_univ _,hk.injective ((congrArg Prod.snd q).symm.trans k0.symm)⟩
    · rintro ⟨_,(ht : t = 0)⟩
      subst t
      exact ⟨_,(center x).symm⟩

theorem reserve_disk (i : C(Euc 2,S)) (j : C(Euc 2 × ℝ,X))
    (axis : ∀ x, j (x,0) = f (i x)) (pre : j ⁻¹' range f = univ ×ˢ ({0} : Set ℝ))
    (r : ℝ) :
    j '' closedBall 0 r ∩ range f = (f.comp i) '' closedBall 0 r := by
  ext y
  constructor
  · rintro ⟨⟨⟨x,t⟩,hx,rfl⟩,h⟩
    have ht : (x,t) ∈ j ⁻¹' range f := h
    rw [pre] at ht
    have e : t = 0 := ht.2
    subst t
    refine ⟨x,?_,(axis x).symm⟩
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (norm_fst_le (x,(0:ℝ))).trans hx
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨(x,0),?_,axis x⟩,⟨i x,rfl⟩⟩
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    simpa [Prod.norm_def] using hx
end SurfaceConcordance.GraphBuild
