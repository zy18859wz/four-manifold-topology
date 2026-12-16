module

public import Brunnian.Appendix.SmoothChartPlane
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth charts of the pair centered at any component point

Shrink radially in the ambient Euclidean chart. The center lies in the
linear subspace, so the two normal coordinates vanish exactly when they
vanish before shrinking. The resulting chart is smooth on the whole
model and its inverse is smooth throughout the open image.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Topology Filter Metric Manifold
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m} {i : Fin m} {p : S (n + 2)}

namespace PairChart

/-- Smoothness in both directions at the center of a pair chart. -/
def SmoothAtCenter (A : PairChart L) : Prop :=
  ContMDiffAt 𝓘(ℝ, Model n) (𝓡 (n + 2)) ∞ A.a 0 ∧
    ∃ b : S (n + 2) → Model n, LeftInverse b A.a ∧
      ContMDiffAt (𝓡 (n + 2)) 𝓘(ℝ, Model n) ∞ b (A.a 0)

/-- Global smooth parametrization with smooth inverse on the open image. -/
def Smooth (A : PairChart L) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) (𝓡 (n + 2)) ∞ A.a ∧
    ∃ b : S (n + 2) → Model n, LeftInverse b A.a ∧
      ContMDiffOn (𝓡 (n + 2)) 𝓘(ℝ, Model n) ∞ b (range A.a)

theorem Smooth.atCenter {A : PairChart L} (h : A.Smooth) : A.SmoothAtCenter := by
  obtain ⟨ha,b,hb,hs⟩ := h
  exact ⟨ha 0,b,hb,hs.contMDiffAt (A.op.isOpen_range.mem_nhds (mem_range_self _))⟩

/-- Shrinking to a Euclidean ball centered on the plane preserves the plane. -/
theorem radial_plane (e : Model n ≃L[ℝ] E (n + 2)) {c : E (n + 2)}
    (hc : (e.symm c).2 = 0) {r : ℝ} (hr : 0 < r) (z : Model n) :
    (e.symm (OpenPartialHomeomorph.univBall c r (e z))).2 = 0 ↔ z.2 = 0 := by
  let t := (Real.sqrt (1 + ‖e z‖ ^ 2))⁻¹
  have ht : t ≠ 0 := by
    unfold t
    positivity
  rw [OpenPartialHomeomorph.univBall,dite_eq_left hr]
  change (e.symm (r • (t • e z) + c)).2 = 0 ↔ z.2 = 0
  rw [map_add,map_smul,map_smul,e.symm_apply_apply,Prod.snd_add,hc,add_zero]
  change r • (t • z.2) = 0 ↔ _
  simp only [smul_eq_zero,hr.ne',ht,false_or]

/-- Restrict a maximal chart to a ball, using a smooth whole-space parametrization. -/
theorem of_ball (e : Model n ≃L[ℝ] E (n + 2))
    (c : OpenPartialHomeomorph (S (n + 2)) (E (n + 2)))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 (n + 2)) ∞ (S (n + 2)))
    (hp : p ∈ c.source) (he : (e.symm (c p)).2 = 0)
    {r : ℝ} (hr : 0 < r) (sub : ball (c p) r ⊆ c.target)
    (flat : ∀ y ∈ ball (c p) r, c.symm y ∈ L.support ↔ (e.symm y).2 = 0) :
    ∃ A : PairChart L, A.a 0 = p ∧ A.Smooth ∧ range A.a ⊆ c.symm '' ball (c p) r := by
  let d : OpenPartialHomeomorph (E (n + 2)) (E (n + 2)) :=
    OpenPartialHomeomorph.univBall (c p) r
  have src : d.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : d.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  have hd (z : Model n) : d (e z) ∈ ball (c p) r := by
    rw [← tgt]
    exact d.map_source (src.ge trivial)
  let a : Model n → S (n + 2) := c.symm ∘ d ∘ e
  have op : IsOpenEmbedding a := by
    let j := (e.toHomeomorph.toOpenPartialHomeomorph.trans d).trans c.symm
    apply j.isOpenEmbedding
    exact eq_univ_of_forall (fun z => ⟨⟨trivial,src.ge trivial⟩,sub (hd z)⟩)
  let A : PairChart L := ⟨a,op,fun u v =>
    (flat _ (hd (u,v))).trans (radial_plane e he hr (u,v))⟩
  refine ⟨A,?_,?_,?_⟩
  · change c.symm (OpenPartialHomeomorph.univBall (c p) r (e 0)) = p
    rw [map_zero,OpenPartialHomeomorph.univBall_apply_zero,c.left_inv hp]
  · have sd : ContDiff ℝ ∞ d := OpenPartialHomeomorph.contDiff_univBall
    have sd' : ContDiffOn ℝ ∞ d.symm (ball (c p) r) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm
    have hs : ContMDiff 𝓘(ℝ, Model n) (𝓡 (n + 2)) ∞ a :=
      (contMDiffOn_symm_of_mem_maximalAtlas hc).comp_contMDiff
        (sd.comp e.contDiff).contMDiff (fun z => sub (hd z))
    refine ⟨hs,e.symm ∘ d.symm ∘ c,?_,?_⟩
    · intro z
      change e.symm (d.symm (c (c.symm (d (e z))))) = z
      rw [c.right_inv (sub (hd z)),d.left_inv (src.ge trivial),e.symm_apply_apply]
    · have hs' : ContMDiffOn (𝓡 (n + 2)) (𝓡 (n + 2)) ∞ c (range A.a) := by
        apply (contMDiffOn_of_mem_maximalAtlas hc).mono
        rintro _ ⟨z,rfl⟩
        exact c.map_target (sub (hd z))
      refine e.symm.contDiff.contMDiff.comp_contMDiffOn (sd'.contMDiffOn.comp hs' ?_)
      rintro _ ⟨z,rfl⟩
      change c (c.symm (d (e z))) ∈ ball (c p) r
      rw [c.right_inv (sub (hd z))]
      exact hd z
  · rintro _ ⟨z,rfl⟩
    exact mem_image_of_mem _ (hd z)

end PairChart

namespace Link

/-- A chart can be chosen in any prescribed neighborhood and meets just
the specified component there. -/
theorem smooth_chart_within (hp : p ∈ L.component i) {U : Set (S (n + 2))}
    (hu : U ∈ 𝓝 p) :
    ∃ A : PairChart L, A.a 0 = p ∧ A.Smooth ∧ range A.a ⊆ U ∧
      ∀ u v, A.a (u,v) ∈ L.component i ↔ v = 0 := by
  obtain ⟨e,c,hc,hp',he,flat⟩ := normal_form_at hp
  have iso : ∀ᶠ q in 𝓝 p, q ∈ L.support → q ∈ L.component i := by
    obtain ⟨x,rfl⟩ := hp
    simpa only [image_univ,component] using L.isolate_param i x isOpen_univ (mem_univ _)
  have tend : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.symm.continuousAt (c.map_source hp')).tendsto
    rwa [c.left_inv hp'] at h
  have near : ∀ᶠ y in 𝓝 (c p), y ∈ c.target ∧
      (c.symm y ∈ L.support ↔ (e.symm y).2 = 0) ∧
      c.symm y ∈ U ∧ (c.symm y ∈ L.support → c.symm y ∈ L.component i) :=
    (c.open_target.eventually_mem (c.map_source hp')).and
      (flat.and ((tend.eventually hu).and (tend.eventually iso)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨A,ha,hs,im⟩ := PairChart.of_ball e c hc hp' he hr (fun _ hy => (sub hy).1)
    (fun _ hy => (sub hy).2.1)
  refine ⟨A,ha,hs,im.trans ?_,fun u v => ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (sub hy).2.2.1
  · rw [← A.pair u v]
    refine ⟨fun h => mem_iUnion.mpr ⟨i,h⟩,?_⟩
    obtain ⟨y,hy,eq⟩ := im (mem_range_self (u,v))
    rw [← eq]
    exact (sub hy).2.2.2

theorem smooth_chart_at (hp : p ∈ L.component i) :
    ∃ A : PairChart L, A.a 0 = p ∧ A.SmoothAtCenter := by
  obtain ⟨A,hA,h,_,_⟩ := smooth_chart_within hp univ_mem
  exact ⟨A,hA,h.atCenter⟩

end Link
end Brunnian.Appendix
