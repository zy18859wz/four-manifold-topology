import SurfaceConcordance.CellMarked
import SurfaceConcordance.InsertLocalization

/-! Both inclusions in the localization theorem in a pointed cover.
Only the map at the lifted surface basepoint needs to be an isomorphism. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
  [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] [PathConnectedSpace E]
  (o : OrientedAtlas 4 X) (p : C(E,X)) (w : E) (hp : IsCoveringMap (p : E → X))
  {f : C(S,X)} (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
  (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  {v : S} {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)

include hg genus in
theorem localization_lift (pi : Function.Bijective (FundamentalGroup.map F v))
    (coh : H1Vanishing (Cell.coeff f v)) :
    (thetaLift p w hp F hf ef.isEmbedding.injective ef.contMDiff).range =
      (Sphere.mH o p w).range := by
  let fi := ef.isEmbedding.injective
  let sf := ef.contMDiff
  let θ := thetaLift p w hp F hf fi sf
  have hi : Function.Injective (p ∘ F) := by rw [hf]; exact fi
  have cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus) := by
    rcases eq_or_lt_of_le hg with e|lt
    · exact Or.inr (External.closed_surface_torus S v (e.symm ▸ genus))
    · exact Or.inl (External.closed_surface_centerless S v g lt genus)
  ext a
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨γ,e⟩ := Path.Homotopic.Quotient.mk_surjective k.toMul.toPath
    have ea : mappingClass γ = k := congrArg
      (fun c => Additive.ofMul (FundamentalGroup.fromPath c)) e
    obtain ⟨δ,tr,inj⟩ := trace_by_embeddings p v γ hi pi cases
    have vanish : θ (mappingClass δ) = 0 :=
      continuousQLift_zero_embedded _ p w hp F hf fi fi sf sf (loopTrack_injective p F hf δ inj)
    have eq : θ (mappingClass (γ.trans δ.symm)) = θ k := by
      change θ (-mappingClass δ + mappingClass γ) = _
      rw [map_add,map_neg,vanish,neg_zero,zero_add,ea]
    obtain ⟨B,supp,rel⟩ := localize_loop hg genus p F hf _ (null_trace_difference v tr) coh
    have value : θ k = continuousQLift B p w hp F hf fi fi sf sf :=
      eq.symm.trans (continuousQLift_relEnds _ p w hp F hf fi fi sf sf _ rel)
    rw [show thetaLift p w hp F hf fi sf k = _ from value]
    exact Sphere.supported_mem o p w hp F hf ef B supp
  · rintro ⟨α,rfl⟩
    exact (mem_range_thetaLift_iff p w hp F hf fi sf _).mpr (Sphere.realize o p w hp F hf ef α)

end SurfaceConcordance.Geometric
