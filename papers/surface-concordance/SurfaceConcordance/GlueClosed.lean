import SurfaceConcordance.SumGeometry

/-! Closed pieces and their common seams. The gluing data record the embeddings of
the exteriors and the identified points. The topological comparison is a theorem. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι A S X Y : Type*} {B : ι → Type*} [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X] [TopologicalSpace Y]

structure Joined (a : ι → S → A) (b : ∀ i, S → B i) (X : Type*) [TopologicalSpace X] where
  base : A → X
  limb : ∀ i, B i → X
  left : IsClosedEmbedding base
  right : ∀ i, IsClosedEmbedding (limb i)
  disj : ∀ i j, i ≠ j → ∀ x y, limb i x ≠ limb j y
  seam : ∀ i x y, base x = limb i y ↔ ∃ z, a i z = x ∧ b i z = y
  covers : ∀ p, (∃ x, base x = p) ∨ ∃ i y, limb i y = p

namespace Joined
variable {a : ι → S → A} {b : ∀ i, S → B i} (F : Joined a b X)

theorem meet (i z) : F.base (a i z) = F.limb i (b i z) :=
  (F.seam i _ _).mpr ⟨z,rfl,rfl⟩

theorem closed [Finite ι] {V : Set X} (h : IsClosed (F.base ⁻¹' V))
    (k : ∀ i, IsClosed (F.limb i ⁻¹' V)) : IsClosed V := by
  have e : V = F.base '' (F.base ⁻¹' V) ∪ ⋃ i, F.limb i '' (F.limb i ⁻¹' V) := by
    ext p
    constructor
    · intro hp
      rcases F.covers p with ⟨x,rfl⟩|⟨i,y,rfl⟩
      · exact .inl ⟨x,hp,rfl⟩
      · exact .inr (mem_iUnion.mpr ⟨i,y,hp,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|h)
      · exact hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
      exact hy
  rw [e]
  exact (F.left.isClosedMap _ h).union (isClosed_iUnion_of_finite fun i =>
    (F.right i).isClosedMap _ (k i))

theorem paste [Finite ι] {f : X → Y} (h : Continuous (f ∘ F.base))
    (k : ∀ i, Continuous (f ∘ F.limb i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  exact fun s hs => F.closed (hs.preimage h) fun i => hs.preimage (k i)

theorem lift [Finite ι] (f : C(A,Y)) (g : ∀ i, C(B i,Y))
    (hb : ∀ i z, f (a i z) = g i (b i z)) :
    ∃ L : C(X,Y), (∀ x, L (F.base x) = f x) ∧ ∀ i y, L (F.limb i y) = g i y := by
  have ex (p : X) : ∃ v : Y, (∀ x, F.base x = p → v = f x) ∧
      ∀ i y, F.limb i y = p → v = g i y := by
    rcases F.covers p with ⟨x,rfl⟩|⟨i,y,rfl⟩
    · refine ⟨f x,fun w hw => congrArg f (F.left.isEmbedding.injective hw).symm,?_⟩
      intro i z hz
      obtain ⟨v,rfl,rfl⟩ := (F.seam i x z).mp hz.symm
      exact hb i v
    · refine ⟨g i y,?_,?_⟩
      · intro x hx
        obtain ⟨v,rfl,rfl⟩ := (F.seam i x y).mp hx
        exact (hb i v).symm
      intro j z hz
      by_cases e : j = i
      · subst j
        exact congrArg (g i) ((F.right i).isEmbedding.injective hz).symm
      exact (F.disj j i e z y hz).elim
  choose L hl hr using ex
  have l (x) := hl (F.base x) x rfl
  have r (i y) := hr (F.limb i y) i y rfl
  refine ⟨⟨L,F.paste ?_ ?_⟩,l,r⟩
  · rw [show L ∘ F.base = f from funext l]
    exact f.continuous
  · intro i
    rw [show L ∘ F.limb i = g i from funext (r i)]
    exact (g i).continuous

theorem compare [Finite ι] (G : Joined a b Y) :
    ∃ e : X ≃ₜ Y, (∀ x, e (F.base x) = G.base x) ∧
      ∀ i y, e (F.limb i y) = G.limb i y := by
  obtain ⟨f,hf,kf⟩ := F.lift ⟨G.base,G.left.continuous⟩
    (fun i => ⟨G.limb i,(G.right i).continuous⟩) G.meet
  obtain ⟨g,hg,kg⟩ := G.lift ⟨F.base,F.left.continuous⟩
    (fun i => ⟨F.limb i,(F.right i).continuous⟩) F.meet
  refine ⟨⟨⟨f,g,?_,?_⟩,f.continuous,g.continuous⟩,hf,kf⟩
  · intro p
    rcases F.covers p with ⟨x,rfl⟩|⟨i,y,rfl⟩
    · exact (congrArg g (hf x)).trans (hg x)
    · exact (congrArg g (kf i y)).trans (kg i y)
  · intro p
    rcases G.covers p with ⟨x,rfl⟩|⟨i,y,rfl⟩
    · exact (congrArg f (hg x)).trans (hf x)
    · exact (congrArg f (kg i y)).trans (kf i y)

end Joined
end SurfaceConcordance.Sum.Glue
