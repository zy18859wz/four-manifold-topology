import SurfaceConcordance.FreeFactorInduced

/-! From an ordinary direct sum of coset contributions to the induced
module. The comparison is built on generators and is equivariant. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Representation FreeFactorAction
open scoped MonoidAlgebra Classical TensorProduct
universe u
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Γ : Type u} [Group Γ] {ι : Type} [Fintype ι]
  {B : ι → Type u} [∀ i, AddCommGroup (B i)]
  (K : ι → Subgroup Γ) (τ : ∀ i, Representation ℤ (K i) (B i))
  {M : Type u} [AddCommGroup M]
  (ρ : Representation ℤ Γ M)
  (q : ∀ i, Γ → B i →ₗ[ℤ] M)

abbrev Term (i : ι) := IndV (K i).subtype (τ i)
instance instTermGroup (i : ι) : AddCommGroup (Term K τ i) := by unfold Term; infer_instance
abbrev InducedSum := ∀ i, Term K τ i

/-- Universal property of the direct sum of the vertex groups. -/
def VertexSum : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (f : ∀ i, Γ ⧸ K i → B i →ₗ[ℤ] A),
    ∃! L : M →ₗ[ℤ] A, ∀ i (c : Γ ⧸ K i) b, L (q i c.out b) = f i c b

def basis (i : ι) (g : Γ) : B i →ₗ[ℤ] InducedSum K τ :=
  (LinearMap.single ℤ (Term K τ) i).comp (inducedTensor (K i) (τ i) g)

def action : Representation ℤ Γ (InducedSum K τ) where
  toFun a := LinearMap.pi (fun i => ind (K i).subtype (τ i) a ∘ₗ LinearMap.proj i)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change ind _ _ 1 (v i) = v i
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    funext i
    change ind _ _ (a*b) (v i) = ind (K i).subtype (τ i) a (ind (K i).subtype (τ i) b (v i))
    rw [map_mul]; rfl

theorem action_apply (a : Γ) (v : InducedSum K τ) (i : ι) :
    action K τ a v i = ind (K i).subtype (τ i) a (v i) := rfl

theorem action_basis (a : Γ) (i : ι) (g : Γ) (b : B i) :
    action K τ a (basis K τ i g b) = basis K τ i (a*g) b := by
  funext j
  rw [action_apply]
  change ind (K j).subtype (τ j) a
    (Pi.single (M:=Term K τ) i (inducedTensor (K i) (τ i) g b) j) =
    Pi.single (M:=Term K τ) i (inducedTensor (K i) (τ i) (a*g) b) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,inducedTensor_action]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

variable (bal : ∀ i g (k : K i) b, q i (g*k) b = q i g (τ i k b))
  (eqv : ∀ i g a b, ρ a (q i g b) = q i (a*g) b)
  (up : VertexSum K q)

def assemble (bal : ∀ i g (k : K i) b, q i (g*k) b = q i g (τ i k b)) :
    InducedSum K τ →ₗ[ℤ] M :=
  LinearMap.lsum ℤ (Term K τ) ℤ (fun i =>
    Coinvariants.lift _ (linearExtension (q i))
      (linearExtension_invariant (K i) (τ i) (q i) (bal i)))

theorem assemble_basis (i : ι) (g : Γ) (b : B i) :
    assemble K τ q bal (basis K τ i g b) = q i g b := by
  unfold assemble basis
  rw [LinearMap.comp_apply,LinearMap.single_apply,LinearMap.lsum_piSingle]
  change linearExtension (q i) (MonoidAlgebra.single g⁻¹ (1:ℤ) ⊗ₜ[ℤ] b) = _
  rw [linearExtension_single,inv_inv]

theorem ext_basis {L N : InducedSum K τ →ₗ[ℤ] M}
    (e : ∀ i g b, L (basis K τ i g b) = N (basis K τ i g b)) : L = N := by
  apply LinearMap.pi_ext
  intro i b
  have h : L ∘ₗ LinearMap.single ℤ (Term K τ) i = N ∘ₗ LinearMap.single ℤ (Term K τ) i :=
    inducedTensor_ext _ _ (e i)
  exact LinearMap.congr_fun h b

include bal eqv up in
theorem module_formula :
    ∃ η : M ≃ₗ[ℤ] InducedSum K τ, ∀ a v i,
      η (ρ a v) i = ind (K i).subtype (τ i) a (η v i) := by
  let F := assemble K τ q bal
  have efe (i : ι) (g : Γ) (b : B i) : F (basis K τ i g b) = q i g b :=
    assemble_basis K τ q bal i g b
  obtain ⟨L,hL,_⟩ := up (InducedSum K τ) (fun i c => basis K τ i c.out)
  have all (i : ι) (g : Γ) (b : B i) : L (q i g b) = basis K τ i g b := by
    let c := (QuotientGroup.mk g : Γ ⧸ K i)
    let k : K i := ⟨c.out⁻¹ * g,QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩
    have eq : c.out * k = g := mul_inv_cancel_left _ _
    calc
      _ = L (q i c.out (τ i k b)) := congrArg L ((congrArg (fun x => q i x b) eq.symm).trans (bal i _ k b))
      _ = basis K τ i c.out (τ i k b) := hL i c _
      _ = basis K τ i (c.out*k) b := by
        simp only [basis, LinearMap.comp_apply, inducedTensor_balanced]
      _ = _ := by rw [eq]
  have left : L ∘ₗ F = LinearMap.id := by
    apply ext_basis
    intro i g b
    rw [LinearMap.comp_apply,efe,all]; rfl
  have right : F ∘ₗ L = LinearMap.id := by
    apply (up M (fun i c => q i c.out)).unique
    · intro i c b
      rw [LinearMap.comp_apply,all,efe]
    · exact fun _ _ _ => rfl
  let e : M ≃ₗ[ℤ] InducedSum K τ := LinearEquiv.ofLinearMap L F left right
  refine ⟨e,?_⟩
  intro a v i
  have h : F ∘ₗ action K τ a = ρ a ∘ₗ F := by
    apply ext_basis
    intro j g b
    rw [LinearMap.comp_apply,action_basis,efe,LinearMap.comp_apply,efe,eqv]
  have key : e (ρ a v) = action K τ a (e v) := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change ρ a v = F (action K τ a (L v))
    exact (congrArg (ρ a) (LinearMap.congr_fun right v)).symm.trans (LinearMap.congr_fun h (L v)).symm
  rw [key,action_apply]

end SurfaceConcordance.Sum
