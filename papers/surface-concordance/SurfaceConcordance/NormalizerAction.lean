import SurfaceConcordance.TraceCorrection

/-! Reduction using the old factor. Only its normalizer is needed. The
centralizer inclusion suffices for the second correction, even on a torus. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
section
variable {Γ Λ G K : Type*} [Group Γ] [Group Λ] [Group G] [Group K]
    (ρ α : Λ →* Γ)

theorem comparison_normalizes (β : Λ →* Λ) (onto : Function.Surjective β) (u : Γ)
    (conj : ∀ a, ρ (β a) = u⁻¹ * ρ a * u) : u ∈ Subgroup.normalizer (ρ.range : Set Γ) := by
  apply Subgroup.mem_normalizer_iff''.mpr
  intro h
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,conj a⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := onto b
    rw [conj] at hb
    exact ⟨a,mul_left_cancel (mul_right_cancel hb)⟩

theorem inner_from_product (H : Subgroup G) (j : G × K →* Γ)
    (surface : ρ.range = (H.prod (⊥ : Subgroup K)).map j)
    (norm : Subgroup.normalizer (ρ.range : Set Γ) = (H.prod (⊤ : Subgroup K)).map j)
    (inj : Function.Injective ρ) (β : Λ →* Λ) (onto : Function.Surjective β) (u : Γ)
    (conj : ∀ a, ρ (β a) = u⁻¹ * ρ a * u) :
    ∃ c : Λ, ∀ a, β a = c⁻¹ * a * c := by
  have hu := comparison_normalizes ρ β onto u conj
  rw [norm] at hu
  obtain ⟨⟨h,z⟩,hz,rfl⟩ := hu
  have hm : j (h,1) ∈ ρ.range := by
    rw [surface]
    exact ⟨(h,1),⟨hz.1,Subgroup.one_mem _⟩,rfl⟩
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,fun a => inj ?_⟩
  have ha : ρ a ∈ (H.prod (⊥ : Subgroup K)).map j := surface ▸ (show ρ a ∈ ρ.range from ⟨a,rfl⟩)
  obtain ⟨⟨b,k⟩,hk,e⟩ := ha
  have ek : k = 1 := hk.2
  subst k
  rw [conj,map_mul,map_mul,map_inv,hc,← e,← map_inv,← map_mul,← map_mul,
    ← map_inv,← map_mul,← map_mul]
  apply congrArg j
  ext <;> simp
end

variable {S X W G K : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
    [Group G] [Group K] (i : C(X,W)) {f g : C(S,X)} (v : S)
    (H : Subgroup G) (j : G × K →* FundamentalGroup W ((i.comp g) v))
    (surface : (FundamentalGroup.map (i.comp g) v).range = (H.prod (⊥ : Subgroup K)).map j)
    (norm : Subgroup.normalizer ((FundamentalGroup.map (i.comp g) v).range : Set _) =
      (H.prod (⊤ : Subgroup K)).map j)
    (rotations : ∀ a : K, ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) = j (1,a))

include surface norm rotations in
theorem kill_extra_trace (T A : Track f g) :
    ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) * traceDifference v (T.intoAmbient i) (A.intoAmbient i) ∈
        (FundamentalGroup.map (i.comp g) v).range := by
  have h := Subgroup.centralizer_le_normalizer _ (traceDifference_central v
    (T.intoAmbient i) (A.intoAmbient i))
  rw [norm] at h
  obtain ⟨⟨a,b⟩,hm,he⟩ := h
  obtain ⟨B,hB,hb⟩ := rotations b⁻¹
  refine ⟨B,hB,?_⟩
  rw [surface,← he,hb,← map_mul]
  exact ⟨(a,1),⟨hm.1,Subgroup.one_mem _⟩,by simp⟩

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map (i.comp g) v))

include surface norm hn genus pi in
theorem terminal_isotopy (T : Track f g) (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) :
    ∃ H : (homeoMap φ).Homotopy (ContinuousMap.id S), ∀ t, ∃ u : S ≃ₜ S, ∀ z, H (t,z) = u z := by
  let r := homeoMap φ.symm
  have he : IsEquivalence (homeoMap φ) := by
    refine ⟨r,?_,?_⟩
    · rw [show r.comp (homeoMap φ) = ContinuousMap.id S from
        ContinuousMap.ext (fun z => φ.symm_apply_apply z)]
    · rw [show (homeoMap φ).comp r = ContinuousMap.id S from
        ContinuousMap.ext (fun z => φ.apply_symm_apply z)]
  let b := PathConnectedSpace.somePath v (φ v)
  let U := ContinuousMap.Homotopy.refl (i.comp g)
  let V := (T.intoAmbient i).spaceHomotopy.symm.trans (A.intoAmbient i).spaceHomotopy
  obtain ⟨c,hc⟩ := inner_from_product _ H j surface norm pi _ (External.pi_one_equiv _ he v b).2
    _ (image_conjugacy v φ U V b)
  exact External.baer_isotopy v n hn genus φ b c hc

end Geometric
end SurfaceConcordance
