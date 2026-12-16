module

public import Brunnian.Atlas.MotionTransfer

/-!
# Labelled isotopy and unlabelled equivalence of pairs

The relative set is arbitrary. A pair map carries the entire marked
union onto the target union, with no prescribed action on labels.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} {f : E → F} {ι κ : Type}
    {s : Bool} {R : Set E} {L K N : ι → Set E}

/-- A labelled family is moved to another by a single relative motion. -/
def Isotopic (A : Atlas n E) (s : Bool) (R : Set E) (L K : ι → Set E) : Prop :=
  ∃ H : A.Motion s R, ∀ i, H.last '' L i = K i

/-- Equivalence of marked spaces under an ambient diffeomorphism. -/
def PairDiffTo (A : Atlas n E) (B : Atlas m F) (L : ι → Set E) (K : κ → Set F) : Prop :=
  ∃ f, A.Diffeomorphism B f univ univ ∧ f '' (⋃ i, L i) = ⋃ j, K j

abbrev PairDiff (A : Atlas n E) (L : ι → Set E) (K : κ → Set E) : Prop :=
  A.PairDiffTo A L K

/-- The topological pair condition depends only on the underlying spaces. -/
def PairHomeo (L : ι → Set E) (K : κ → Set F) : Prop :=
  ∃ e : E ≃ₜ F, e '' (⋃ i, L i) = ⋃ j, K j

theorem Smooth.mono {S T : Set E} (h : A.Smooth B f S) (hT : T ⊆ S) :
    A.Smooth B f T := by
  refine ⟨h.1.mono hT,fun i j => ?_⟩
  obtain ⟨u,hu,eu⟩ := h.2 i j
  have sub : A.overlap B f T i j ⊆ A.overlap B f S i j :=
    fun _ hx => ⟨⟨hT hx.1.1,hx.1.2⟩,hx.2⟩
  exact ⟨u,hu.mono (image_mono sub),fun _ hx => eu _ (sub hx)⟩

namespace Diffeomorphism

def homeo (h : A.Diffeomorphism B f univ univ) : E ≃ₜ F := by
  let g := h.inverse.choose
  have hl : LeftInverse g f := fun x => h.inverse.choose_spec.1 (mem_univ x)
  have onto := surjOn_univ.mp h.onto
  have hc : ContinuousOn g (f '' univ) := h.inverse.choose_spec.2.1
  rw [image_univ,onto.range_eq] at hc
  exact ⟨⟨f,g,hl,fun y => by
    obtain ⟨x,rfl⟩ := onto y
    exact congrArg f (hl x)⟩,continuousOn_univ.mp h.smooth.1,continuousOn_univ.mp hc⟩

theorem restrict_image (h : A.Diffeomorphism B f univ univ) (S : Set E) :
    A.Diffeomorphism B f S (f '' S) := by
  obtain ⟨g,hg,gs⟩ := h.inverse
  exact ⟨⟨mapsTo_image _ _,h.smooth.mono (subset_univ _),g,fun x _ => hg (mem_univ x),
    gs.mono (image_mono (subset_univ _))⟩,Subset.rfl⟩

end Diffeomorphism

theorem PairDiffTo.homeo {M : κ → Set F} (h : A.PairDiffTo B L M) :
    PairHomeo L M := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨hf.homeo,e⟩

theorem PairDiffTo.complement {M : κ → Set F} (h : A.PairDiffTo B L M) :
    ∃ f, A.Diffeomorphism B f (⋃ i, L i)ᶜ (⋃ j, M j)ᶜ := by
  obtain ⟨f,hf,e⟩ := h
  have k := hf.restrict_image (⋃ i, L i)ᶜ
  have bi : Bijective f := hf.homeo.bijective
  rw [image_compl_eq bi,e] at k
  exact ⟨f,k⟩

namespace Isotopic

theorem refl (A : Atlas n E) (s : Bool) (R : Set E) (L : ι → Set E) :
    A.Isotopic s R L L :=
  ⟨Motion.refl A s R,fun i => image_id (L i)⟩

theorem symm (h : A.Isotopic s R L K) : A.Isotopic s R K L := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.symm,fun i => ?_⟩
  rw [← hH]
  exact (H.left_atTime 1).image_image (L i)

theorem trans (h : A.Isotopic s R L K) (k : A.Isotopic s R K N) :
    A.Isotopic s R L N := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨J,hJ⟩ := k
  refine ⟨J.comp H,fun i => ?_⟩
  rw [Motion.last,Motion.comp_atTime,image_comp]
  change J.last '' (H.last '' L i) = N i
  rw [hH,hJ]

theorem forget (h : A.Isotopic s R L K) : A.Isotopic false R L K := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.forget,hH⟩

theorem relative {S : Set E} (h : A.Isotopic s R L K) (sub : S ⊆ R) :
    A.Isotopic s S L K := by
  obtain ⟨H,hH⟩ := h
  exact ⟨{ H with fixed := fun t x hx => H.fixed t x (sub hx) },hH⟩

theorem reindex (h : A.Isotopic s R L K) (a : κ → ι) :
    A.Isotopic s R (L ∘ a) (K ∘ a) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun i => hH (a i)⟩

theorem homeo (h : A.Isotopic s R L K) : PairHomeo L K := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.homeo 1,?_⟩
  rw [image_iUnion]
  exact iUnion_congr hH

theorem pair (h : A.Isotopic true R L K) : A.PairDiff L K := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.last,H.diff 1,?_⟩
  rw [image_iUnion]
  exact iUnion_congr hH

/-- A smooth motion to a relabelled target is enough to identify the pairs. -/
theorem pair_of_relabel {M : κ → Set E} {a : ι → κ}
    (h : A.Isotopic true R L (M ∘ a)) (ha : Surjective a) : A.PairDiff L M := by
  obtain ⟨f,hf,e⟩ := h.pair
  exact ⟨f,hf,e.trans (ha.iUnion_comp M)⟩

end Isotopic
end Brunnian.Classifying.Atlas
