module

public import Brunnian.StandardSphere.Smooth

/-!
# Diffeomorphisms and homeomorphisms of round spheres

A prescribed formula on the coordinate sphere comes from a Mathlib
diffeomorphism exactly when the embedded diffeomorphism test holds.
The two point maps commute with both inverses and all markings.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology
open scoped Manifold ContDiff

variable {n m : ℕ} {ι κ : Type} {a b : V → V} {f : S n → S m} {g : S m → S n}

theorem left_iff (hn : n < 10) (h : ∀ x, a (point x) = point (f x))
    (k : ∀ y, b (point y) = point (g y)) :
    LeftInverse g f ↔ LeftInvOn b a (sphere n) := by
  constructor
  · intro l z hz
    obtain ⟨x,rfl⟩ := (full hn).ge hz
    rw [h,k,l x]
  · intro l x
    have eq := l (point_mem hn x)
    rw [h,k] at eq
    exact point_inj hn eq

theorem continuous_iff (hn : n < 10) (hm : m < 10) (h : ∀ x, a (point x) = point (f x)) :
    Continuous f ↔ ContinuousOn a (sphere n) := by
  rw [← full hn,← image_univ,(point_embedding hn).isInducing.continuousOn_image_iff,
    continuousOn_univ,show a ∘ point = point ∘ f from funext h,
    ← (point_embedding hm).continuous_iff]

theorem realize_homeo (hn : n < 10) (hm : m < 10) {e : S n ≃ₜ S m}
    (h : ∀ x, a (point x) = point (e x)) : TopIso a (sphere n) (sphere m) := by
  have k := express_apply hm e.symm
  exact ⟨maps hn hm h,(continuous_iff hn hm h).mp e.continuous,express e.symm,
    maps hm hn k,(continuous_iff hm hn k).mp e.symm.continuous,
    (left_iff hn h k).mp e.symm_apply_apply,(left_iff hm k h).mp e.apply_symm_apply⟩

theorem topIso_iff (hn : n < 10) (hm : m < 10) :
    TopIso a (sphere n) (sphere m) ↔ ∃ e : S n ≃ₜ S m, ∀ x, a (point x) = point (e x) := by
  constructor
  · intro ha
    obtain ⟨b,hb,l,r⟩ := ha.inverse_exists
    obtain ⟨f,h⟩ := recover_map hn hm ha.maps
    obtain ⟨g,k⟩ := recover_map hm hn hb.maps
    exact ⟨⟨⟨f,g,(left_iff hn h k).mpr l,(left_iff hm k h).mpr r⟩,
      (continuous_iff hn hm h).mpr ha.continuous,(continuous_iff hm hn k).mpr hb.continuous⟩,h⟩
  · rintro ⟨e,h⟩
    exact realize_homeo hn hm h

theorem realize_diff (hn : n < 10) (hm : m < 10) {e : S n ≃ₘ⟮𝓡 n, 𝓡 m⟯ S m}
    (h : ∀ x, a (point x) = point (e x)) : IsDiff a (sphere n) (sphere m) := by
  have k := express_apply hm e.symm
  have top := realize_homeo hn hm (e := e.toHomeomorph) h
  exact ⟨⟨top.maps,(smooth_iff hn hm h).mp e.contMDiff,express e.symm,
    (left_iff hn h k).mp e.symm_apply_apply,
    ((smooth_iff hm hn k).mp e.symm.contMDiff).mono top.maps.image_subset⟩,top.onto⟩

theorem diff_iff (hn : n < 10) (hm : m < 10) :
    IsDiff a (sphere n) (sphere m) ↔
      ∃ e : S n ≃ₘ⟮𝓡 n, 𝓡 m⟯ S m, ∀ x, a (point x) = point (e x) := by
  constructor
  · intro ha
    obtain ⟨b,hb,l,r⟩ := ha.inverse_exists
    obtain ⟨f,h⟩ := recover_map hn hm ha.maps
    obtain ⟨g,k⟩ := recover_map hm hn hb.maps
    exact ⟨⟨⟨f,g,(left_iff hn h k).mpr l,(left_iff hm k h).mpr r⟩,
      (smooth_iff hn hm h).mpr ha.smooth,(smooth_iff hm hn k).mpr hb.smooth⟩,h⟩
  · rintro ⟨e,h⟩
    exact realize_diff hn hm h

theorem diffeomorphic_iff (hn : n < 10) (hm : m < 10) :
    Diffeomorphic (sphere n) (sphere m) ↔ Nonempty (S n ≃ₘ⟮𝓡 n, 𝓡 m⟯ S m) := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨e,_⟩ := (diff_iff hn hm).mp ha
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨_,realize_diff hn hm (express_apply hn e)⟩

def marks (L : ι → Set (S n)) (i : ι) : Region := point '' L i

def pull (n : ℕ) (L : ι → Region) (i : ι) : Set (S n) := point ⁻¹' L i

theorem marks_pull (hn : n < 10) {L : ι → Region} (h : ∀ i, L i ⊆ sphere n) :
    marks (pull n L) = L :=
  funext fun i => image_preimage hn (h i)

theorem pull_marks (hn : n < 10) (L : ι → Set (S n)) : pull n (marks L) = L :=
  funext fun i => (point_inj hn).preimage_image (L i)

theorem mark_iff (hm : m < 10) (h : ∀ x, a (point x) = point (f x))
    (U : Set (S n)) (W : Set (S m)) :
    f '' U = W ↔ a '' (point '' U) = point '' W := by
  rw [image_eq h]
  exact (point_inj hm).image_injective.eq_iff.symm

theorem mark_union_iff (hm : m < 10) (h : ∀ x, a (point x) = point (f x))
    (L : ι → Set (S n)) (K : κ → Set (S m)) :
    f '' (⋃ i, L i) = (⋃ i, K i) ↔ a '' (⋃ i, marks L i) = ⋃ i, marks K i := by
  rw [mark_iff hm h,image_iUnion (f := point) (s := L),image_iUnion (f := point) (s := K)]
  rfl

/-- Pair equivalence for ordinary Mathlib spheres with no condition on labels. -/
def PairDiff (L : ι → Set (S n)) (K : κ → Set (S n)) : Prop :=
  ∃ e : S n ≃ₘ⟮𝓡 n, 𝓡 n⟯ S n, e '' (⋃ i, L i) = ⋃ j, K j

theorem pairDiff_iff (hn : n < 10) (L : ι → Set (S n)) (K : κ → Set (S n)) :
    PairDiff L K ↔ Brunnian.PairDiff (sphere n) (marks L) (marks K) := by
  constructor
  · rintro ⟨e,he⟩
    have h := express_apply hn e
    exact ⟨_,realize_diff hn hn h,(mark_union_iff hn h L K).mp he⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨e,h⟩ := (diff_iff hn hn).mp ha
    exact ⟨e,(mark_union_iff hn h L K).mpr he⟩

end Brunnian.StandardSphere
