module

public import Brunnian.Branched.Whitney

/-!
# Comparing abstract and embedded smooth structures

An atlas is given on a topological space of its own. Smoothness on a
subset is tested on the coordinate changes for every pair of charts.
The definitions here do not require the space itself to be embedded,
and they work for arbitrary subsets, such as a face of a cut manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

namespace Atlas

def coord (A : Atlas n E) (i : E) (x : E) : V := (A.chart i x).val

/-- The part of the domain where a chosen coordinate expression applies. -/
def overlap (A : Atlas n E) (B : Atlas m F) (f : E → F) (s : Set E)
    (i : E) (j : F) : Set E := s ∩ (A.chart i).source ∩ f ⁻¹' (B.chart j).source

/-- Smoothness in charts, allowing boundary and arbitrary source subsets. -/
def Smooth (A : Atlas n E) (B : Atlas m F) (f : E → F) (s : Set E) : Prop :=
  ContinuousOn f s ∧ ∀ i j, ∃ g,
    SmoothOn g (A.coord i '' A.overlap B f s i j) ∧
    ∀ x ∈ A.overlap B f s i j, g (A.coord i x) = B.coord j (f x)

/-- The smooth inverse is tested in target charts along the image. -/
structure Embedding (A : Atlas n E) (B : Atlas m F) (f : E → F)
    (s : Set E) (t : Set F) : Prop where
  maps : MapsTo f s t
  smooth : A.Smooth B f s
  inverse : ∃ g : F → E, LeftInvOn g f s ∧ B.Smooth A g (f '' s)

structure Diffeomorphism (A : Atlas n E) (B : Atlas m F) (f : E → F)
    (s : Set E) (t : Set F) : Prop extends A.Embedding B f s t where
  onto : SurjOn f s t

theorem smooth_id (A : Atlas n E) (s : Set E) : A.Smooth A id s := by
  refine ⟨continuousOn_id,fun i j => ?_⟩
  obtain ⟨g,hg,eq⟩ := A.transition i j
  exact ⟨g,hg.mono (image_mono (fun _ h => ⟨h.1.2,h.2⟩)),fun _ h => eq _ ⟨h.1.2,h.2⟩⟩

theorem diff_id (A : Atlas n E) (s : Set E) : A.Diffeomorphism A id s s :=
  ⟨⟨fun _ h => h,A.smooth_id _,id,fun _ _ => rfl,A.smooth_id _⟩,
    fun x hx => ⟨x,hx,rfl⟩⟩

/-- The one-chart atlas on an embedded manifold. -/
def native (X : Body n) : Atlas n X.pts where
  model _ := X
  chart _ := OpenPartialHomeomorph.refl _
  center _ := trivial
  transition _ _ := ⟨id,.id _,fun _ _ => rfl⟩

end Atlas

/-- A smooth identification of the given atlas with an embedded model. -/
structure Realization (A : Atlas n E) where
  body : Body n
  identify : body.pts ≃ₜ E
  compat : ∀ i, ∃ g : V → V,
    IsDiff g (Subtype.val '' (identify ⁻¹' (A.chart i).source))
      (Subtype.val '' (A.chart i).target) ∧
      ∀ x : body.pts, identify x ∈ (A.chart i).source →
        g x = A.coord i (identify x)

namespace Realization

theorem exists_of_whitney (W : Whitney) (hn : n ≤ 4) [T2Space E]
    [SecondCountableTopology E] [PathConnectedSpace E] (A : Atlas n E) :
    Nonempty (Realization A) := by
  obtain ⟨M,h,k⟩ := W hn E A
  exact ⟨M,h,k⟩

def native (X : Body n) : Realization (Atlas.native X) :=
  ⟨X,Homeomorph.refl _,fun _ => ⟨id,.id _,fun _ _ => rfl⟩⟩

variable {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)

def point (e : E) : V := (P.identify.symm e).val

theorem embedding : IsEmbedding P.point :=
  IsEmbedding.subtypeVal.comp P.identify.symm.isEmbedding

theorem inj : Injective P.point := P.embedding.injective

theorem mem (e : E) : P.point e ∈ P.body.pts := (P.identify.symm e).property

theorem full : P.point '' univ = P.body.pts := by
  ext x
  constructor
  · rintro ⟨e,_,rfl⟩
    exact P.mem _
  · intro hx
    refine ⟨P.identify ⟨x,hx⟩,trivial,?_⟩
    simp [point]

theorem mem_image {s : Set E} {x : E} : P.point x ∈ P.point '' s ↔ x ∈ s :=
  P.inj.mem_set_image

theorem coordinates (i : E) : ∃ g : V → V,
    IsDiff g (P.point '' (A.chart i).source) (Subtype.val '' (A.chart i).target) ∧
    ∀ x ∈ (A.chart i).source, g (P.point x) = A.coord i x := by
  obtain ⟨g,hg,he⟩ := P.compat i
  have eq : P.point '' (A.chart i).source =
      Subtype.val '' (P.identify ⁻¹' (A.chart i).source) := by
    ext x
    constructor
    · rintro ⟨e,h,rfl⟩
      exact ⟨P.identify.symm e,by simpa using h,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨P.identify y,h,by simp [point]⟩
  refine ⟨g,eq.symm ▸ hg,fun x hx => ?_⟩
  simpa [point] using he (P.identify.symm x) (by simpa using hx)

def express (f : E → F) : V → V := extend P.point (Q.point ∘ f) id

@[simp] theorem express_apply (f : E → F) (x : E) :
    P.express Q f (P.point x) = Q.point (f x) :=
  P.inj.extend_apply _ _ _

end Realization
end Brunnian.Classifying
