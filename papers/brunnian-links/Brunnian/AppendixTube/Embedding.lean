module

public import Brunnian.AppendixTube.Inverse
public import Brunnian.StandardSphere.Immersion

/-!
# Smooth embedding criterion for product coordinates

Apply the smooth local retraction criterion with the product of the
Euclidean model spaces as one model, then recover the product model
with corners. This also applies to reparametrized tubes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

theorem product_embedding {A B E F G : Type} [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [C : ChartedSpace (ModelProd E F) A] [ChartedSpace G B]
    [IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,F)) ∞ A] [IsManifold 𝓘(ℝ,G) ∞ B]
    {f : A → B} {g : B → A} (e : IsEmbedding f)
    (h : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,G) ∞ f)
    (k : ∀ x, ContMDiffAt 𝓘(ℝ,G) (𝓘(ℝ,E).prod 𝓘(ℝ,F)) ∞ g (f x))
    (l : LeftInverse g f) :
    IsSmoothEmbedding (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,G) ∞ f := by
  let _ : ChartedSpace (E × F) A := C
  let _ : IsManifold 𝓘(ℝ,E × F) ∞ A := by rw [modelWithCornersSelf_prod]; infer_instance
  rw [← modelWithCornersSelf_prod] at h k ⊢
  exact ⟨StandardSphere.Normal.immersion h (fun x => ⟨g,k x,Eventually.of_forall l⟩),e⟩

theorem Tubes.smooth_of_inverse {n m : ℕ} {L : Link n m} (T : Tubes L)
    (h : ∀ i, ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 (n+2)) ∞ (T.map i) ∧
      ∀ p, ContMDiffAt (𝓡 (n+2)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (T.inverse i) (T.map i p)) :
    T.Smooth :=
  fun i => product_embedding (T.op i).isEmbedding (h i).1 (h i).2 (T.inverse_left i)

end Brunnian.AppendixTube
