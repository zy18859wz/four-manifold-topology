import SurfaceConcordance.BandSixSlide

/-! Extending the slide over the entire three-manifold. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

abbrev mc := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,Plane)
def block : Set Model := univ ×ˢ square

theorem box_sub : box ⊆ block := by
  rintro x ⟨p,q,r⟩
  exact ⟨p,⟨by linarith [q.1],by linarith [q.2]⟩,r⟩

theorem block_compact : IsCompact block :=
  isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)

def spread (u : Plane → Plane) (p : Model) : Model := (p.1,u p.2)
def frozen (u : Plane → Plane) := ∀ p ∉ square, u p = p
variable (a : OpenPartialHomeomorph N Model) (hb : block ⊆ a.target) {u : Plane → Plane}
    (fix : frozen u) (safe : MapsTo u square square)

def action (a : OpenPartialHomeomorph N Model) (u : Plane → Plane) (p : N) :=
  if p ∈ a.source then a.symm (spread u (a p)) else p

include fix in
theorem off {p : N} (h : p ∉ a.symm '' block) : action a u p = p := by
  by_cases hp : p ∈ a.source
  · have hx : (a p).2 ∉ square := fun h' => h ⟨_,⟨mem_univ _,h'⟩,a.left_inv hp⟩
    rw [action,if_pos hp,spread,fix _ hx,Prod.mk.eta,a.left_inv hp]
  · exact if_neg hp

include hb fix safe in
theorem remains {p : N} (hp : p ∈ a.source) : spread u (a p) ∈ a.target := by
  by_cases h : (a p).2 ∈ square
  · exact hb ⟨mem_univ _,safe h⟩
  · rw [spread,fix _ h,Prod.mk.eta]
    exact a.map_source hp

include hb fix safe in
theorem acts {p : N} (hp : p ∈ a.source) :
    action a u p ∈ a.source ∧ a (action a u p) = spread u (a p) := by
  rw [action,if_pos hp]
  exact ⟨a.map_target (remains a hb fix safe hp),a.right_inv (remains a hb fix safe hp)⟩

include hb fix safe in
theorem undone (v : Plane → Plane) (left : Function.LeftInverse v u) :
    Function.LeftInverse (action a v) (action a u) := by
  intro p
  by_cases hp : p ∈ a.source
  · obtain ⟨inside,eq⟩ := acts a hb fix safe hp
    rw [action,if_pos inside,eq]
    simp only [spread,left _,Prod.mk.eta,a.left_inv hp]
  · have h : action a u p = p := if_neg hp
    rw [h]
    exact if_neg hp

variable [ChartedSpace (Euc 3) N] [T2Space N]
    (sm : ContMDiffOn (𝓡 3) mc ∞ a a.source)
    (si : ContMDiffOn mc (𝓡 3) ∞ a.symm a.target)

include hb fix safe sm si in
theorem act_smooth (su : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ u) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (action a u) := by
  intro p
  by_cases hp : p ∈ a.source
  · have m : ContMDiff mc mc ∞ (spread u) := contMDiff_fst.prodMk (su.comp contMDiff_snd)
    have s := (si.contMDiffAt (a.open_target.mem_nhds (remains a hb fix safe hp))).comp p
      (f:=spread u ∘ a) ((m _).comp p (sm.contMDiffAt (a.open_source.mem_nhds hp)))
    apply s.congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds hp] with q hq using if_pos hq
  · have cl := (block_compact.image_of_continuousOn (a.continuousOn_symm.mono hb)).isClosed
    have out : p ∉ a.symm '' block := by
      rintro ⟨m,hm,rfl⟩
      exact hp (a.map_target (hb hm))
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [cl.isOpen_compl.mem_nhds out] with q hq using off a fix hq

theorem invariant {e : planar} (fix : frozen e) : MapsTo e square square := by
  intro p hp
  by_contra h
  exact h ((e.injective (fix _ h)).symm ▸ hp)

theorem frozen_inv {e : planar} (fix : frozen e) : frozen e.symm :=
  fun p hp => e.symm_apply_eq.mpr (fix _ hp).symm

include hb sm si in
def motion (e : planar) (h : frozen e) : Diffeomorph (𝓡 3) (𝓡 3) N N ∞ where
  toEquiv := ⟨action a e,action a e.symm,undone a hb h (invariant h) _ e.symm_apply_apply,
    undone a hb (frozen_inv h) (invariant (frozen_inv h)) _ e.apply_symm_apply⟩
  contMDiff_toFun := act_smooth a hb h (invariant h) sm si e.contMDiff
  contMDiff_invFun := act_smooth a hb (frozen_inv h) (invariant (frozen_inv h)) sm si e.symm.contMDiff

end SurfaceConcordance.GraphBuild.Separation
