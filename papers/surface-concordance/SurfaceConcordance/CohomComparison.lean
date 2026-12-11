import SurfaceConcordance.CohomSingular
import SurfaceConcordance.ChartConnectivity

/-! Comparison with singular H¹. For any path-connected base this is
a statement about all singular one-simplices and all real two-simplices.
On charted spaces the transport is locally trivial in a basis of open sets. -/
noncomputable section
namespace SurfaceConcordance.LocalOne
open Topology Set
variable {S M : Type*} [TopologicalSpace S] [AddCommGroup M] {v x y : S}
    (b : ∀ x : S, Path v x) (ρ : Representation ℤ (FundamentalGroup S v) M)

theorem singular_iff (hb : b v = Path.refl v) :
    SingularVanishing b ρ ↔ H1Vanishing ρ := by
  constructor
  · intro h c hc
    let f := fun (x y : S) (p : Path x y) => c (hol b p)
    have hf : SingularCocycle b ρ f := by
      intro x y z p q r tri
      unfold f
      rw [← hol_congr b (filling_relation tri),hol_trans,hc]
    obtain ⟨m,hm⟩ := h f hf
    refine ⟨m v,fun g => ?_⟩
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have e : hol b p = g := (hol_loop b hb p).trans (congrArg FundamentalGroup.fromPath hp)
    rw [← e]
    exact hm p
  · intro h c hc
    exact hc.descend hb h

theorem marked_iff [PathConnectedSpace S] :
    SingularVanishing (marking v) ρ ↔ H1Vanishing ρ :=
  singular_iff _ ρ (marking_base v)

def isom (g : FundamentalGroup S v) : M ≃ₗ[ℤ] M where
  toLinearMap := ρ g
  invFun := ρ g⁻¹
  left_inv a := by
    change ρ g⁻¹ (ρ g a) = a
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  right_inv a := by
    change ρ g (ρ g⁻¹ a) = a
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl

/-- A compatible trivialization on U, in the path groupoid definition
of a local system. No continuity requirement is placed on cochains. -/
def TrivialOn (U : Set S) : Prop :=
  ∃ τ : U → M ≃ₗ[ℤ] M, ∀ ⦃x y : U⦄ (p : Path x y) (a : M),
    τ y (ρ (hol b (p.map continuous_subtype_val)) a) = τ x a

theorem trivial_on (U : Set S) [SimplyConnectedSpace U] : TrivialOn b ρ U := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let l (x : U) := PathConnectedSpace.somePath x u
  refine ⟨fun x => isom ρ (hol b ((l x).map continuous_subtype_val)),?_⟩
  intro x y p a
  have h := (SimplyConnectedSpace.paths_homotopic (p.trans (l y)) (l x)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,S))
  have e := hol_congr b h
  rw [Path.map_trans,hol_trans] at e
  change ρ (hol b ((l y).map continuous_subtype_val))
      (ρ (hol b (p.map continuous_subtype_val)) a) =
    ρ (hol b ((l x).map continuous_subtype_val)) a
  rw [← Module.End.mul_apply,← map_mul,e]

theorem locally_trivial {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H S] (J : ModelWithCorners ℝ E H)
    (x : S) (V : Set S) (h : V ∈ 𝓝 x) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ TrivialOn b ρ U := by
  obtain ⟨U,op,mem,sub,ctr⟩ := chart_contractible_neighbourhood J x V h
  let _ := ctr
  exact ⟨U,op,mem,sub,trivial_on b ρ U⟩

end SurfaceConcordance.LocalOne
