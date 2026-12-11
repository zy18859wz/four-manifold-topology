import SurfaceConcordance.CohomContraction
import SurfaceConcordance.CohomDuality
import SurfaceConcordance.SumInduction

/-! Proposition 6.2, vanishing for every injective surface homomorphism
landing in the old factor. The proof works over arbitrary coefficient
groups on the new factors, with their given actions. -/
noncomputable section
namespace SurfaceConcordance
open FreeFactorAction Geometric Representation
open scoped Manifold ContDiff
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem H1Vanishing.pull {G M N : Type*} [Group G] [AddCommGroup M] [AddCommGroup N]
    {τ : Representation ℤ G N} (h : H1Vanishing τ) (σ : Representation ℤ G M)
    (e : M ≃ₗ[ℤ] N) (he : ∀ g x, e (σ g x) = τ g (e x)) :
    H1Vanishing σ := by
  intro c hc
  have cy : ∀ g k, e (c (g*k)) = e (c g) + τ g (e (c k)) := by
    intro g k
    rw [hc,map_add,he]
  obtain ⟨b,hb⟩ := h (fun g => e (c g)) cy
  refine ⟨e.symm b,fun g => e.injective ?_⟩
  rw [map_sub,he,LinearEquiv.apply_symm_apply]
  exact hb g

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (o : OrientedAtlas 2 S) (s : S)
    {Γ : Type u} [Group Γ] (ρ : FundamentalGroup S s →* Γ) (hinj : Function.Injective ρ)

include hinj o in
theorem induced_term_H1_vanishing (asph : HasContractibleCover S)
    {B : Type*} [AddCommGroup B] (K : Subgroup Γ)
    (τ : Representation ℤ K B) (sep : Separated ρ.range K) :
    H1Vanishing ((ind K.subtype τ).comp ρ) := by
  let H := ρ.range
  let e : FundamentalGroup S s ≃* H := MonoidHom.ofInjective hinj
  have h := h1_from_duality s o asph (Bar.copiesRep H K B e)
    (Bar.regular_homology H K B e)
  apply h.pull _ (inducedCopiesEquiv H K sep τ)
  intro a z
  exact inducedCopiesEquiv_comm H K sep τ (e a) z

variable {ι : Type} {B : ι → Type u} [∀ i, AddCommGroup (B i)]
    {M : Type u} [AddCommGroup M]

include hinj o in
/-- For an arbitrary injective surface homomorphism into the old subgroup,
the restriction of the computed module has zero first local cohomology.
The outer product represents a direct sum in the finite-index case used
in the manuscript. The double-coset sums inside it may be infinite. -/
theorem induced_H1_vanishing (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus s g)
    (P : Subgroup Γ) (inside : ρ.range ≤ P)
    (K : ι → Subgroup Γ) (τ : ∀ i, Representation ℤ (K i) (B i))
    (sep : ∀ i, Separated P (K i))
    (σ : Representation ℤ Γ M) (η : M ≃ₗ[ℤ] Sum.InducedSum K τ)
    (comm : ∀ a v i, η (σ a v) i = ind (K i).subtype (τ i) a (η v i)) :
    H1Vanishing (σ.comp ρ) := by
  have asph := surface_aspherical s g hg genus
  intro c hc
  have component (i : ι) : ∃ m : Sum.Term K τ i, ∀ a,
      η (c a) i = ind (K i).subtype (τ i) (ρ a) m - m := by
    have separated : Separated ρ.range (K i) :=
      fun u h hh hu => sep i u h (inside hh) hu
    apply induced_term_H1_vanishing o s ρ hinj asph (K i) (τ i) separated
      (fun a => η (c a) i)
    intro a b
    rw [hc,map_add,Pi.add_apply,MonoidHom.comp_apply,comm]
    rfl
  choose m hm using component
  refine ⟨η.symm m,fun a => η.injective ?_⟩
  funext i
  rw [map_sub,Pi.sub_apply,MonoidHom.comp_apply,comm,LinearEquiv.apply_symm_apply]
  exact hm i a

end SurfaceConcordance
