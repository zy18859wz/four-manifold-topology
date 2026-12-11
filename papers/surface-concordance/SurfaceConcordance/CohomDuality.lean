import SurfaceConcordance.CohomBar
import SurfaceConcordance.AsphericalInputs
import SurfaceConcordance.ProductStatement

/-! Poincaré duality in degree one on a closed orientable K(G,1) surface.
The coefficient module is arbitrary. No regular, induced, or connected-sum
coefficient module occurs in either external input. -/
noncomputable section
namespace SurfaceConcordance
open Geometric
open scoped Manifold ContDiff

/-- Classical, Hatcher, §1.B, Examples 1B.2 and 1B.14. -/
axiom External.surface_contractible_cover (S : Type*) [TopologicalSpace S]
    [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (s : S) [Infinite (FundamentalGroup S s)] :
    HasContractibleCover S

/-- Classical Poincaré duality with local coefficients in dimension two,
written using the bar resolution of the fundamental group of a K(G,1).
See docs/Cohom.md for chain conventions, sources and scope. -/
axiom External.surface_bar_duality (S : Type*) [TopologicalSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S] [ConnectedSpace S]
    (o : OrientedAtlas 2 S) (s : S) (asph : HasContractibleCover S)
    {M : Type*} [AddCommGroup M] (ρ : Representation ℤ (FundamentalGroup S s) M) :
    Nonempty (Bar.Hup1 ρ ≃+ Bar.H1 ρ)

variable {S : Type*} [TopologicalSpace S] (s : S) (g : ℕ)
    (hg : 1 ≤ g) (genus : HasSurfaceGenus s g)

include hg genus in
theorem surface_group_infinite : Infinite (FundamentalGroup S s) := by
  obtain ⟨e⟩ := genus
  let i : Fin (2*g) := ⟨0,by omega⟩
  let ev : FundamentalGroup S s → ℤ :=
    fun a => (e (Group.Abelianization.of a)).toAdd i
  apply Infinite.of_surjective ev
  intro n
  obtain ⟨b,hb⟩ := e.surjective (Multiplicative.ofAdd (fun _ => n))
  obtain ⟨a,ha⟩ := Group.Abelianization.surjective_of (FundamentalGroup S s) b
  refine ⟨a,?_⟩
  rw [show ev a = (e (Group.Abelianization.of a)).toAdd i from rfl,ha,hb]
  rfl

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S]

include hg genus in
theorem surface_aspherical : HasContractibleCover S := by
  let _ := surface_group_infinite s g hg genus
  exact External.surface_contractible_cover S s

theorem h1_from_duality [IsManifold (𝓡 2) ∞ S]
    (o : OrientedAtlas 2 S) (asph : HasContractibleCover S)
    {M : Type*} [AddCommGroup M] (ρ : Representation ℤ (FundamentalGroup S s) M)
    (h : Subsingleton (Bar.H1 ρ)) : H1Vanishing ρ := by
  obtain ⟨e⟩ := External.surface_bar_duality S o s asph ρ
  exact (Bar.vanish_iff ρ).mpr ⟨fun x y => e.injective (h.elim _ _)⟩

end SurfaceConcordance
