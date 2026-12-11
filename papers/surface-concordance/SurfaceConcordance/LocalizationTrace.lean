import SurfaceConcordance.Aspherical

/-! The first reduction of Theorem 6.1 for an arbitrary ambient manifold.
The correction is the inverse of a loop of embeddings with the given trace.
The output trace is nullhomotopic upstairs, with an actual square filling. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff

variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]

def mappingClass {F : C(S,E)} (γ : Path F F) :
    Additive (FundamentalGroup C(S,E) F) :=
  Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

theorem null_trace_difference {F : C(S,E)} (v : S) {γ δ : Path F F}
    (tr : traceClass v γ = traceClass v δ) :
    ((γ.trans δ.symm).map (evaluateAt v E).continuous).Homotopic (Path.refl (F v)) := by
  have eq : traceClass v (γ.trans δ.symm) = 1 := by
    change FundamentalGroup.map (evaluateAt v E) F
      ((mappingClass δ).toMul⁻¹ * (mappingClass γ).toMul) = 1
    rw [map_mul,map_inv]
    change (traceClass v δ)⁻¹ * traceClass v γ = 1
    rw [tr,inv_mul_cancel]
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath eq)

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]
  [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f : C(S,X)}
  {v : S} {x : X} {b : Path x (f v)} (C : SubgroupCover x (surfaceImage f v b))
  (fi : Function.Injective f) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
  (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
  (pi : Function.Injective (FundamentalGroup.map f v))

theorem theta_zero_of_slices (δ : Path (C.preferred f v b) (C.preferred f v b))
    (inj : ∀ t, Function.Injective (C.projection ∘ δ t)) :
    theta C fi sf (mappingClass δ) = 0 := by
  let F := C.preferred f v b
  let hf := (C.preferred_spec f v b).2.1
  exact (congrArg C.vectorEquiv (continuousQLift_zero_embedded (loopTrack C.projection F hf δ)
    C.projection C.point C.covering F hf fi fi sf sf (loopTrack_injective C.projection F hf δ inj))).trans
    C.vectorEquiv.map_zero

include hg genus pi in
theorem cancel_basepoint_trace (γ : Path (C.preferred f v b) (C.preferred f v b)) :
    ∃ δ : Path (C.preferred f v b) (C.preferred f v b),
      (∀ t, Function.Injective (C.projection ∘ δ t)) ∧
      ((γ.trans δ.symm).map (evaluateAt v C.Total).continuous).Homotopic
        (Path.refl (C.preferred f v b v)) ∧
      theta C fi sf (mappingClass (γ.trans δ.symm)) = theta C fi sf (mappingClass γ) := by
  have cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus) := by
    rcases eq_or_lt_of_le hg with e|lt
    · exact Or.inr (External.closed_surface_torus S v (e.symm ▸ genus))
    · exact Or.inl (External.closed_surface_centerless S v g lt genus)
  let F := C.preferred f v b
  have fs := C.preferred_spec f v b
  have bij : Function.Bijective (FundamentalGroup.map F v) :=
    (preferredLiftFundamentalEquiv C.projection C.covering C.point f v (C.access f v b)
      (C.image_at_mark f v b) F fs.1 fs.2.1 pi).bijective
  have hi : Function.Injective (C.projection ∘ F) := by rw [fs.2.1]; exact fi
  obtain ⟨δ,tr,inj⟩ := trace_by_embeddings C.projection v γ hi bij cases
  refine ⟨δ,inj,null_trace_difference v tr,?_⟩
  change theta C fi sf (-mappingClass δ + mappingClass γ) = _
  rw [map_add,map_neg,theta_zero_of_slices C fi sf δ inj,neg_zero,zero_add]

include hg genus pi in
/-- Every value in R is realized by an actual loop of maps whose evaluation
at the marked point admits a nullhomotopy relative to its endpoints. -/
theorem mem_indeterminacy_iff_null_trace (w : ObstructionVector (surfaceImage f v b)) :
    w ∈ indeterminacy C fi sf ↔
      ∃ γ : Path (C.preferred f v b) (C.preferred f v b),
        (γ.map (evaluateAt v C.Total).continuous).Homotopic (Path.refl (C.preferred f v b v)) ∧
        theta C fi sf (mappingClass γ) = w := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨γ,e⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.toPath
    have ea : mappingClass γ = a := congrArg
      (fun k => Additive.ofMul (FundamentalGroup.fromPath k)) e
    obtain ⟨δ,_,nul,eq⟩ := cancel_basepoint_trace C fi sf g hg genus pi γ
    exact ⟨γ.trans δ.symm,nul,eq.trans (congrArg (theta C fi sf) ea)⟩
  · rintro ⟨γ,_,eq⟩
    exact ⟨mappingClass γ,eq⟩

end SurfaceConcordance.Geometric
