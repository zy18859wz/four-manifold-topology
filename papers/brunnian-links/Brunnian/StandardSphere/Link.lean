module

public import Brunnian.StandardSphere.Embedding

/-!
# Links of ordinary round spheres

A family of prescribed coordinate subsets is a sphere system exactly
when a family of Mathlib smooth embeddings realizes those very subsets.
The parametrizations carry the labels. Equivalence of pairs only
records the image of the union.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Appendix Set Function Manifold
open scoped Manifold ContDiff

namespace StandardSphere

variable {n m : ℕ}

/-- The image can be prescribed as a subset of the ambient space. -/
theorem component_iff (hn : n < 10) (hm : m < 10) (C : Region) :
    C ⊆ sphere m ∧ Diffeomorphic (sphere n) C ↔
    ∃ f : S n → S m, IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f ∧ point '' range f = C := by
  constructor
  · rintro ⟨hc,a,ha⟩
    have hd : IsEmb a (sphere n) (sphere m) := ha.toIsEmb.restrict Subset.rfl
      (fun _ hx => hc (ha.maps hx))
    obtain ⟨f,hf,h⟩ := (embedding_iff hn hm).mp hd
    exact ⟨f,hf,(range_eq hn h).symm.trans ha.image⟩
  · rintro ⟨f,hf,rfl⟩
    have h := express_apply hn f
    have hd := realize_emb hn hm h hf
    exact ⟨image_subset hm _,_,hd.on_image Subset.rfl (range_eq hn h)⟩

end StandardSphere

namespace Appendix.Link
open StandardSphere

variable {n m k : ℕ}

def coordinates (L : Link n m) : Fin m → Region := marks L.component

theorem coordinates_subset (L : Link n m) (hn : n + 2 < 10) (i : Fin m) :
    L.coordinates i ⊆ sphere (n + 2) := StandardSphere.image_subset hn _

theorem coordinates_support (L : Link n m) :
    (⋃ i, L.coordinates i) = point '' L.support := image_iUnion.symm

theorem coordinates_component (L : Link n m) (hn : n + 2 < 10) (i : Fin m) :
    Diffeomorphic (sphere n) (L.coordinates i) :=
  ((component_iff (by omega : n < 10) hn _).mpr ⟨L.param i,L.embedded i,rfl⟩).2

theorem coordinates_disjoint (L : Link n m) (hn : n + 2 < 10) :
    Pairwise (fun i j => Disjoint (L.coordinates i) (L.coordinates j)) :=
  fun _ _ hij => (disjoint_image_iff (point_inj hn)).mpr (L.disjoint hij)

theorem system (L : Link 2 m) : SphereSystem L.coordinates (sphere 4) :=
  ⟨L.coordinates_subset (by decide),L.coordinates_component (by decide),
    L.coordinates_disjoint (by decide)⟩

theorem pair_iff (L : Link n m) (K : Link n k) (hn : n + 2 < 10) :
    (∃ e : S (n+2) ≃ₘ⟮𝓡 (n+2), 𝓡 (n+2)⟯ S (n+2), e '' L.support = K.support) ↔
      Brunnian.PairDiff (sphere (n+2)) L.coordinates K.coordinates :=
  pairDiff_iff hn L.component K.component

end Appendix.Link

namespace StandardSphere

variable {n m : ℕ}

theorem coordinates_iff (hn : n + 2 < 10) (L : Fin m → Region) :
    ((∀ i, L i ⊆ sphere (n + 2)) ∧ (∀ i, Diffeomorphic (sphere n) (L i)) ∧
      Pairwise (fun i j => Disjoint (L i) (L j))) ↔
      ∃ K : Link n m, K.coordinates = L := by
  constructor
  · rintro ⟨sub,spheres,disj⟩
    have ex (i : Fin m) := (component_iff (by omega : n < 10) hn (L i)).mp
      ⟨sub i,spheres i⟩
    choose f hf h using ex
    refine ⟨⟨f,hf,?_⟩,funext h⟩
    intro i j hij
    apply (disjoint_image_iff (point_inj hn)).mp
    rw [h,h]
    exact disj hij
  · rintro ⟨K,rfl⟩
    exact ⟨K.coordinates_subset hn,K.coordinates_component hn,K.coordinates_disjoint hn⟩

theorem link_iff (L : Fin m → Region) :
    SphereSystem L (sphere 4) ↔ ∃ K : Link 2 m, K.coordinates = L := by
  refine ⟨fun h => (coordinates_iff (n := 2) (by decide) L).mp
    ⟨h.sub,h.spheres,h.disjoint⟩,?_⟩
  rintro ⟨K,rfl⟩
  exact K.system

theorem component_family_iff (L : Fin m → Set (S 4)) :
    SphereSystem (marks L) (sphere 4) ↔ ∃ K : Link 2 m, K.component = L := by
  rw [link_iff]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,funext fun i => (point_inj (by decide : 4 < 10)).image_injective ?_⟩
    exact congrFun hK i
  · rintro ⟨K,rfl⟩
    exact ⟨K,rfl⟩

end StandardSphere
end Brunnian
