import SurfaceConcordance.SumMV
import SurfaceConcordance.SumInduction

/-! The direct-sum property survives the change from the homology groups
of the covering spaces to the homotopy groups downstairs. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Set Topology
universe u
set_option maxHeartbeats 1000000

variable {Γ : Type u} [Group Γ] {ι : Type}
    {B : ι → Type u} [∀ i, AddCommGroup (B i)] (K : ι → Subgroup Γ)
    {M X : Type u} [AddCommGroup M] [TopologicalSpace X]
    (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    (H : M ≃ₗ[ℤ] H₂ X) (E : ∀ i, B i ≃ₗ[ℤ] H₂ (Y i))
    (j : ∀ i, Γ → C(Y i,X)) (V : ι → Set X)

def vertexMap (i : ι) (g : Γ) : B i →ₗ[ℤ] M :=
  H.symm.toLinearMap ∘ₗ hm (j i g) ∘ₗ (E i).toLinearMap

theorem vertex_sum
    (par : ∀ i, Partition (V i) (fun c : Γ ⧸ K i => j i c.out))
    (sep : Pairwise fun i k => Disjoint (V i) (V k))
    (iso : Function.Bijective (hm (inclusion (⋃ i, V i)))) :
    VertexSum K (vertexMap Y H E j) := by
  intro A aa f
  let I := Σ i, Γ ⧸ K i
  let q : ∀ t : I, C(Y t.1,X) := fun t => j t.1 t.2.out
  have part : Partition (⋃ i, V i) (B:=fun t : I => Y t.1) q :=
    Partition.join (J:=fun i => Γ ⧸ K i) (j:=fun i c => j i c.out) par sep
  let F : ∀ t : I, H₂ (Y t.1) →ₗ[ℤ] A := fun t => f t.1 t.2 ∘ₗ (E t.1).symm.toLinearMap
  obtain ⟨L,hL,uniq⟩ := part.extend iso A F
  refine ⟨L ∘ₗ H.toLinearMap,?_,?_⟩
  · intro i c b
    change L (H (H.symm (hm (q ⟨i,c⟩) (E i b)))) = _
    rw [LinearEquiv.apply_symm_apply,hL]
    change f i c ((E i).symm (E i b)) = _
    rw [LinearEquiv.symm_apply_apply]
  · intro R hR
    have eq : R ∘ₗ H.symm.toLinearMap = L := by
      apply uniq
      rintro ⟨i,c⟩ b
      have h := hR i c ((E i).symm b)
      change R (H.symm (hm (j i c.out) (E i ((E i).symm b)))) = _ at h
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    apply LinearMap.ext
    intro m
    rw [← eq]
    change R m = R (H.symm (H m))
    rw [LinearEquiv.symm_apply_apply]

end SurfaceConcordance.Sum
