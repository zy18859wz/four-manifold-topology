import SurfaceConcordance.BandSixTransfer
import SurfaceConcordance.BandSixPath

/-! Move a common rim through a smooth annular surface chart. The
incoming bands need not coincide in a collar or be disjoint in space. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

open Family CircleCount
variable [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N]
    {f : C(S,N)}
    (ann : OpenPartialHomeomorph N Model) (hb : block ⊆ ann.target)
    (sm : ContMDiffOn (𝓡 3) mc ∞ ann ann.source)
    (si : ContMDiffOn mc (𝓡 3) ∞ ann.symm ann.target)
    (levelSet : ∀ p ∈ ann.source, p ∈ range f ↔ (ann p).2.2 = 0)
    (Z : Set N) (avoid : Disjoint Z (ann.symm '' block))
    (s : S) (base : f s ∈ Z)

include hb sm si levelSet avoid base in
theorem displace (ef : IsEmbedding f)
    (b : Cylinder → N) (orig : NeatBand b (range f)) (away : Disjoint (b '' strip) Z)
    (rim : ∀ p ∈ b '' strip ∩ range f, p ∈ ann.source ∧ (ann p).2 = 0)
    (t : FundamentalGroup N (f s)) (core : basedCore b f s t) (n : ℕ) :
    ∃ b' : Cylinder → N, NeatBand b' (range f) ∧ Disjoint (b' '' strip) Z ∧
      b' '' strip ∩ range f ⊆ plateau ann n ∧ basedCore b' f s t := by
  obtain ⟨e,h,y,move⟩ := slide (GraphBuild.center n) ⟨(center_pos _).le,center_small _⟩
  have frozenE : frozen e := h
  let u := motion ann hb sm si e frozenE
  have fix : ∀ p ∈ Z, u p = p := fun _ hp => off ann frozenE (Set.disjoint_left.mp avoid hp)
  have keep (p : N) : u p ∈ range f ↔ p ∈ range f := by
    by_cases hp : p ∈ ann.source
    · obtain ⟨hu,eq⟩ := acts ann hb frozenE (invariant frozenE) hp
      change action ann e p ∈ range f ↔ p ∈ range f
      rw [levelSet _ hu,eq,levelSet _ hp]
      change (e (ann p).2).2 = 0 ↔ (ann p).2.2 = 0
      rw [y]
    · rw [show u p = p from if_neg hp]
  refine ⟨u ∘ b,transport_band u (range f) keep orig,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hz
    exact Set.disjoint_left.mp away ⟨x,hx,(u.injective (fix _ hz)).symm⟩ hz
  · rintro _ ⟨⟨x,hx,rfl⟩,surf⟩
    obtain ⟨src,eq⟩ := rim _ ⟨mem_image_of_mem _ hx,(keep _).mp surf⟩
    obtain ⟨hu,he⟩ := acts ann hb frozenE (invariant frozenE) src
    refine ⟨hu,?_⟩
    change ann (action ann e (b x)) ∈ univ ×ˢ flat (GraphBuild.center n) ×ˢ Ioo (-1:ℝ) 1
    rw [he,spread,eq,move]
    exact ⟨mem_univ _,(inside _ (center_pos _)).1,by norm_num,by norm_num⟩
  · exact transport_core u.continuous ef keep (motionPath ann e) (motion_cont ann hb frozenE)
      (motion_start ann e) (motion_stop ann e)
      (fun r => off ann (between_off frozenE r) (Set.disjoint_left.mp avoid base)) core

end SurfaceConcordance.GraphBuild.Separation

