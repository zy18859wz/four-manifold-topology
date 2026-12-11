import SurfaceConcordance.OrientedMonodromy

/-! The height difference descends to a continuous section of the quotient
line. Its zero locus is the image of the raised double points. -/
noncomputable section
namespace SurfaceConcordance.SignLine
open Set Topology Raised
variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (A : C(M,X × I)) (h : C(M,ℝ))

def heightSection : C(UnorderedDouble A,Total A) where
  toFun := Quotient.lift (fun q => mk (q,delta A h q)) (by
    rintro q r (rfl|rfl)
    · rfl
    · rw [delta_swap]; exact change_sheet _ _)
  continuous_toFun := continuous_quot_lift _
    (continuous_mk.comp (continuous_id.prodMk (continuous_delta A h)))

theorem heightSection_over (u : UnorderedDouble A) :
    projection (heightSection A h u) = u := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  rfl

theorem heightSection_length (q : OrderedDouble A) :
    length (heightSection A h (forgetOrder q)) = |delta A h q| := rfl

theorem heightSection_zero :
    {u | length (heightSection A h u) = 0} = forgetOrder '' zeroes A h := by
  ext u
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  change |delta A h q| = 0 ↔ q ∈ forgetOrder ⁻¹' (forgetOrder '' zeroes A h)
  rw [saturated,abs_eq_zero]
  rfl

def heightSectionDouble [T2Space M] (s : Small h) :
    UnorderedDouble (circleMap A h) ≃ₜ {u | length (heightSection A h u) = 0} :=
  (unorderedCircle A h s).trans (Homeomorph.setCongr (heightSection_zero A h).symm)

theorem zeros_on_circle [T2Space M] (K : ConnectedComponents (UnorderedDouble A))
    (e : CircleCount.componentSet K ≃ₜ FamilyParity.Round)
    (f : C(FamilyParity.Round,UnorderedDouble A)) (inj : Function.Injective f)
    (ran : range f = CircleCount.componentSet K)
    (simple : ∀ q ∈ CircleCount.orderedOver K, delta A h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A h) U) :
    (Nat.card ↥(CircleCount.componentSet K ∩ {u | length (heightSection A h u) = 0}) : ZMod 2) =
      w1Circle f := by
  rw [heightSection_zero,w1_circle f inj,ran]
  exact component_parity A h K ⟨e⟩ simple
end SurfaceConcordance.SignLine
