import SurfaceConcordance.SevenSmoothInput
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

/-- Both signs of the attaching parameter give smooth coordinates on
the *same* prescribed annulus. -/
theorem face_coordinates (j : C(Cycle × Width,S))
    (reg : ∀ a σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : Plane, z.2 ∈ thin →
      RegularAt 2 (fun y : Plane => j (ang (y.1+a),clipW (σ*y.2))) z)
    (L : C(Box,N)) (edge : ∀ u w, L (boxOut ((1,u),w)) = f (j (u,w)))
    (r : ℝ) (hr : r = -1 ∨ r = 1) (z : Plane) (hz : z.2 ∈ thin) :
    ∃ g : Plane → S, RegularAt 2 g z ∧
      (fun y : Plane => L (boxParam ((y.1,r),y.2))) =ᶠ[𝓝 z] f ∘ g := by
  rcases hr with rfl|rfl
  · refine ⟨_,reg (1/2) (-1) (.inr rfl) z hz,?_⟩
    filter_upwards [continuousAt_snd (isOpen_Ioo.mem_nhds hz)] with y hy
    simp only [face_minus _ _ hy,edge,Function.comp_apply,neg_one_mul]
  · refine ⟨_,reg 0 1 (.inl rfl) z hz,?_⟩
    exact Eventually.of_forall (fun y => by simp only [face_plus,edge,Function.comp_apply,add_zero,one_mul])

theorem rectify_box (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (j : C(Cycle × Width,S))
    (reg : ∀ a σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : Plane, z.2 ∈ thin →
      RegularAt 2 (fun y : Plane => j (ang (y.1+a),clipW (σ*y.2))) z)
    (L : C(Box,N)) (el : IsClosedEmbedding L)
    (edge : ∀ u w, L (boxOut ((1,u),w)) = f (j (u,w)))
    (face : ∀ x, L x ∈ range f ↔ boxBase x ∈ range Klein.rim)
    (u : C(Mobius,N)) (axis : ∀ p, L (axisBox p) = u p)
    (hz : IsClosed Z) (dis : Disjoint (range u) Z) :
    ∃ (h : N ≃ₜ N) (H : (ContinuousMap.id N).Homotopy (homeoMap h)),
      (∀ r, ∀ x ∈ range f ∪ Z, H (r,x) = x) ∧
      ∀ x, angular x ∈ strip →
        NeatAt 3 angular strip (parametrization ((homeoMap h).comp u)) (range f) x := by
  let P := L.comp boxParam
  have center (y) : P (y,0) = u (sample (angular y)) := by
    change L (boxParam (y,0)) = _
    rw [boxParamAxis,axis]
  have loc (x) (_ : x ∈ domain3) : ∃ U ∈ 𝓝 x, InjOn P (U ∩ domain3) := by
    obtain ⟨U,hU,hi⟩ := boxParam_local x
    exact ⟨U,hU,fun _ hy _ hz e => hi hy hz (el.injective e)⟩
  have cover : ∃ A : Set (Plane × ℝ), IsCompact A ∧ A ⊆ domain3 ∧ range u ⊆ P '' A := by
    refine ⟨(Icc 0 (0+1) ×ˢ Icc (-1) 1) ×ˢ {0},
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton,?_,?_⟩
    · rintro ⟨⟨a,b⟩,w⟩ ⟨⟨_,hb⟩,hw⟩
      change w = 0 at hw
      subst w
      exact ⟨⟨⟨mem_univ _,hb⟩,mem_univ _⟩,zero_thin⟩
    · rintro _ ⟨p,rfl⟩
      obtain ⟨y,hy,rfl⟩ := sample_surj p
      let r := AddCircle.equivIco (1:ℝ) 0 (ang y.1)
      have angle_eq : ang r.val = ang y.1 := AddCircle.coe_equivIco
      have he : angular (r.val,y.2) = angular y := Prod.ext angle_eq rfl
      refine ⟨((r.val,y.2),0),⟨⟨Ico_subset_Icc_self r.property,hy.2⟩,rfl⟩,?_⟩
      rw [center,he]
  obtain ⟨h,H,fixed,neat⟩ := External.relative_chart_smoothing f ef P loc
    (fun x hx y hy e => by
      obtain ⟨a,σ,s,t,k⟩ := boxParam_step x y hx hy (el.injective e)
      exact ⟨a,σ,s,t,fun z hz => congrArg L (k z hz)⟩)
    (fun x hx => (face _).trans (boxParamFace x hx)) (face_coordinates j reg L edge)
    (range u) Z (isCompact_range u.continuous) hz dis cover
  refine ⟨h,H,fixed,fun x hx => neat_slice (P:=h ∘ P) hx
    (fun y _ => congrArg h (center y)) (neat (x,0) ⟨⟨hx,mem_univ _⟩,zero_thin⟩ ?_)⟩
  exact ⟨_,(center x).symm⟩

end GraphBuild.Cyclic
end SurfaceConcordance
