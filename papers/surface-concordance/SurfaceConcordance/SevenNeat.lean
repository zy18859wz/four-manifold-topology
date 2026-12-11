import SurfaceConcordance.SevenRectify
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open Klein (Ann Mobius)
open Filter
variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PathConnectedSpace S] [SecondCountableTopology S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    {f : C(S,N)} {Z : Set N}

/-- Rectify a specific block relative to the whole surface and the
protected closed set. All three of the incidence, deck and base-path
conditions are transported in the original fixed target. -/
theorem neat_of_block (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (s : S)
    (t : FundamentalGroup N (f s)) (c : C(Cycle,S)) (j : C(Cycle × Width,S))
    (reg : ∀ a σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : Plane, z.2 ∈ thin →
      RegularAt 2 (fun y : Plane => j (ang (y.1+a),clipW (σ*y.2))) z)
    (L : C(Box,N)) (el : IsClosedEmbedding L)
    (edge : ∀ a w, L (boxOut ((1,a),w)) = f (j (a,w)))
    (face : ∀ x, L x ∈ range f ↔ boxBase x ∈ range Klein.rim)
    (u : C(Mobius,N)) (axis : ∀ p, L (axisBox p) = u p)
    (eu : IsClosedEmbedding u) (rimEq : ∀ a, u (Klein.rim a) = f (c a))
    (cut : u ⁻¹' range f = range Klein.rim)
    (hz : IsClosed Z) (dis : Disjoint (parametrization u '' strip) Z)
    (core : basedCore (parametrization u) f s t) :
    ∃ b : Cylinder → N, NeatBand b (range f) ∧ Disjoint (b '' strip) Z ∧
      b '' strip ∩ range f = range (f.comp c) ∧ basedCore b f s t ∧
      (∀ a, b (a,1) = f (c a)) := by
  have avoid : Disjoint (range u) Z := by
    apply dis.mono_left
    rintro _ ⟨p,rfl⟩
    obtain ⟨y,m,rfl⟩ := sample_surj p
    exact ⟨_,m,rfl⟩
  obtain ⟨h,H,fix,neat⟩ := rectify_box ef j reg L el edge face u axis hz avoid
  have hf (x) (hx : x ∈ range f ∪ Z) : h x = x :=
    (H.apply_one x).symm.trans (fix 1 x hx)
  let v := (homeoMap h).comp u
  have rim' (a) : v (Klein.rim a) = f (c a) :=
    (congrArg h (rimEq a)).trans (hf _ (.inl (mem_range_self _)))
  have cut' : v ⁻¹' range f = range Klein.rim := by
    rw [← cut]
    ext p
    constructor
    · rintro ⟨z,hz'⟩
      exact ⟨z,h.injective ((hf _ (.inl (mem_range_self _))).trans hz')⟩
    · rintro ⟨z,hz'⟩
      exact ⟨z,(hf _ (.inl (mem_range_self _))).symm.trans (congrArg h hz')⟩
  have ev : IsClosedEmbedding v := h.isClosedEmbedding.comp eu
  obtain ⟨cont,fib,seam,meet⟩ := strip_data v ev rim' cut'
  let J : u.Homotopy v := {
    toFun := fun x => H (x.1,u x.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))
    map_zero_left := fun p => H.apply_zero _
    map_one_left := fun p => H.apply_one _ }
  refine ⟨parametrization v,⟨cont,fib,seam,neat⟩,?_,meet,
    core_after_homotopy J (fun r => fix r _ (.inl ⟨_,(rimEq 0).symm⟩)) core,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hZ
    have a : h (parametrization u x) = parametrization u x := h.injective (hf _ (.inr hZ))
    exact disjoint_left.mp dis ⟨x,hx,rfl⟩ (a ▸ (show h (parametrization u x) ∈ Z from hZ))
  · intro a
    have e : toAnn (a,1) = (0,a) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [toAnn_val (x:=(a,1)) ⟨mem_univ _,by norm_num,le_rfl⟩]
      norm_num
    exact (congrArg (v ∘ Klein.reflect.q) e).trans (rim' a)

end GraphBuild.Cyclic
end SurfaceConcordance
