module

public import Brunnian.Atlas.MotionPairs

/-!
# Local calculus for maps of atlases

Smoothness on a subset is local in the relative topology. Composition
and the inverse on the image of an embedding only require charts on the
spaces involved. This also applies to noncompact covering spaces.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function Topology

variable {n m k : ℕ} {E F G : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {A : Atlas n E} {B : Atlas m F} {C : Atlas k G}
    {s : Set E} {t : Set F} {r : Set G} {f f' : E → F} {g : F → G}

theorem coord_inj (A : Atlas n E) (i : E) : InjOn (A.coord i) (A.chart i).source :=
  fun _ hx _ hy h => (A.chart i).injOn hx hy (Subtype.ext h)

theorem coord_open (A : Atlas n E) (i : E) {U : Set E} (hu : IsOpen U) :
    ∃ W : Region, IsOpen W ∧ ∀ x ∈ (A.chart i).source, A.coord i x ∈ W ↔ x ∈ U := by
  have h : IsEmbedding (fun z : (A.chart i).source => A.coord i z) :=
    IsEmbedding.subtypeVal.comp
      (IsEmbedding.subtypeVal.comp (A.chart i).toHomeomorphSourceTarget.isEmbedding)
  obtain ⟨W,hW,e⟩ := h.isInducing.isOpen_iff.mp (hu.preimage continuous_subtype_val)
  exact ⟨W,hW,fun x hx => Set.ext_iff.mp e ⟨x,hx⟩⟩

namespace Smooth

theorem congr (hf : A.Smooth B f s) (he : EqOn f' f s) : A.Smooth B f' s := by
  refine ⟨hf.1.congr he,fun i j => ?_⟩
  obtain ⟨u,hu,eu⟩ := hf.2 i j
  have sub : A.overlap B f' s i j ⊆ A.overlap B f s i j := by
    intro x hx
    refine ⟨hx.1,?_⟩
    change f x ∈ (B.chart j).source
    rw [← he hx.1.1]
    exact hx.2
  exact ⟨u,hu.mono (image_mono sub),fun x hx => (eu x (sub hx)).trans
    (congrArg (B.coord j) (he hx.1.1).symm)⟩

/-- To test one coordinate expression we may work near each point of
its source. The partial inverse of the source chart joins the expressions. -/
theorem of_local_coord (hc : ContinuousOn f s)
    (h : ∀ i j, ∀ x ∈ A.overlap B f s i j, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ u, SmoothOn u (A.coord i '' (A.overlap B f s i j ∩ U)) ∧
        ∀ y ∈ A.overlap B f s i j ∩ U, u (A.coord i y) = B.coord j (f y)) :
    A.Smooth B f s := by
  refine ⟨hc,fun i j => ?_⟩
  let _ : Nonempty E := ⟨i⟩
  let v := invFunOn (A.coord i) (A.chart i).source
  have hv : LeftInvOn v (A.coord i) (A.chart i).source :=
    (A.coord_inj i).leftInvOn_invFunOn
  refine ⟨B.coord j ∘ f ∘ v,?_,fun x hx => congrArg (B.coord j ∘ f) (hv hx.1.2)⟩
  apply SmoothOn.of_local
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,hU,hxU,u,hu,eu⟩ := h i j x hx
  obtain ⟨W,hW,eW⟩ := A.coord_open i hU
  refine ⟨W,hW,(eW x hx.1.2).mpr hxU,(hu.mono ?_).congr ?_⟩
  · rintro _ ⟨⟨y,hy,rfl⟩,hyW⟩
    exact mem_image_of_mem _ ⟨hy,(eW y hy.1.2).mp hyW⟩
  · rintro _ ⟨⟨y,hy,rfl⟩,hyW⟩
    rw [comp_apply,comp_apply,hv hy.1.2,eu y ⟨hy,(eW y hy.1.2).mp hyW⟩]

theorem of_local
    (h : ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ A.Smooth B f (s ∩ U)) :
    A.Smooth B f s := by
  apply of_local_coord
  · apply continuousOn_of_locally_continuousOn
    intro x hx
    obtain ⟨U,hU,hxU,hf⟩ := h x hx
    exact ⟨U,hU,hxU,hf.1⟩
  · intro i j x hx
    obtain ⟨U,hU,hxU,hf⟩ := h x hx.1.1
    obtain ⟨u,hu,eu⟩ := hf.2 i j
    have sub : A.overlap B f s i j ∩ U ⊆ A.overlap B f (s ∩ U) i j :=
      fun _ hy => ⟨⟨⟨hy.1.1.1,hy.2⟩,hy.1.1.2⟩,hy.1.2⟩
    exact ⟨U,hU,hxU,u,hu.mono (image_mono sub),fun y hy => eu y (sub hy)⟩

/-- Choose a middle chart at the image of the given point. -/
theorem comp (hg : B.Smooth C g t) (hf : A.Smooth B f s) (hm : MapsTo f s t) :
    A.Smooth C (g ∘ f) s := by
  apply of_local_coord (hg.1.comp hf.1 hm)
  intro i j x hx
  let l := f x
  obtain ⟨U,hU,eU⟩ := continuousOn_iff'.mp hf.1 _ (B.chart l).open_source
  obtain ⟨u,hu,eu⟩ := hf.2 i l
  obtain ⟨v,hv,ev⟩ := hg.2 l j
  let R := A.overlap C (g ∘ f) s i j ∩ U
  have sub : R ⊆ A.overlap B f s i l :=
    fun _ hy => ⟨hy.1.1,(eU.ge ⟨hy.2,hy.1.1.1⟩).1⟩
  have fm : MapsTo f R (B.overlap C g t l j) :=
    fun _ hy => ⟨⟨hm hy.1.1.1,(sub hy).2⟩,hy.1.2⟩
  refine ⟨U,hU,(eU.le ⟨B.center l,hx.1.1⟩).1,v ∘ u,
    hv.comp (hu.mono (image_mono sub)) ?_,fun y hy => ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [eu y (sub hy)]
    exact mem_image_of_mem _ (fm hy)
  · rw [comp_apply,eu y (sub hy),ev _ (fm hy),comp_apply]

end Smooth

theorem Embedding.comp (hg : B.Embedding C g t r) (hf : A.Embedding B f s t) :
    A.Embedding C (g ∘ f) s r := by
  obtain ⟨u,hu,su⟩ := hf.inverse
  obtain ⟨v,hv,sv⟩ := hg.inverse
  refine ⟨hg.maps.comp hf.maps,hg.smooth.comp hf.smooth hf.maps,u ∘ v,?_,?_⟩
  · exact fun _ hx => (congrArg u (hv (hf.maps hx))).trans (hu hx)
  · have hsub : (g ∘ f) '' s ⊆ g '' t := by
      rw [image_comp]
      exact image_mono hf.maps.image_subset
    apply su.comp (sv.mono hsub)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(hv (hf.maps hx)).symm⟩

namespace Diffeomorphism

theorem image (h : A.Diffeomorphism B f s t) : f '' s = t :=
  Subset.antisymm h.maps.image_subset h.onto

theorem comp (hg : B.Diffeomorphism C g t r) (hf : A.Diffeomorphism B f s t) :
    A.Diffeomorphism C (g ∘ f) s r :=
  ⟨hg.toEmbedding.comp hf.toEmbedding,hg.onto.comp hf.onto⟩

theorem inverse_exists (h : A.Diffeomorphism B f s t) :
    ∃ u : F → E, B.Diffeomorphism A u t s ∧ LeftInvOn u f s ∧ LeftInvOn f u t := by
  obtain ⟨u,hu,su⟩ := h.inverse
  rw [h.image] at su
  have hm : MapsTo u t s := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := h.onto hy
    rwa [hu hx]
  have hr : LeftInvOn f u t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := h.onto hy
    exact congrArg f (hu hx)
  exact ⟨u,⟨⟨hm,su,f,hr,h.smooth.mono hm.image_subset⟩,
    fun x hx => ⟨f x,h.maps hx,hu hx⟩⟩,hu,hr⟩

/-- The underlying topological chart of a diffeomorphism between open sets. -/
def partialHomeo (h : A.Diffeomorphism B f s t) (hs : IsOpen s) (ht : IsOpen t) :
    OpenPartialHomeomorph E F where
  toFun := f
  invFun := h.inverse_exists.choose
  source := s
  target := t
  map_source' := h.maps
  map_target' := h.inverse_exists.choose_spec.1.maps
  left_inv' := h.inverse_exists.choose_spec.2.1
  right_inv' := h.inverse_exists.choose_spec.2.2
  continuousOn_toFun := h.smooth.1
  continuousOn_invFun := h.inverse_exists.choose_spec.1.smooth.1
  open_source := hs
  open_target := ht

end Diffeomorphism
end Brunnian.Classifying.Atlas
