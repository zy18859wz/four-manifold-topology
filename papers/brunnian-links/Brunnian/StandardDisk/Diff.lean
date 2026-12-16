module

public import Brunnian.StandardDisk.Smooth

/-!
# Homeomorphisms and diffeomorphisms of the closed ball

The pair comparison asks only that the supports correspond. No
ordering of components or pointwise boundary condition is imposed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function

variable {n m : ℕ} {a : V → V} {e : B n ≃ₜ B m} {ι κ : Type}

theorem realize_homeo (hn : n ≤ 10) (hm : m ≤ 10)
    (h : ∀ x, a (point x) = point (e x)) : TopIso a (disk n) (disk m) := by
  have k := express_apply hm e.symm
  exact ⟨maps hn hm h,(continuous_iff hn hm h).mp e.continuous,express e.symm,
    maps hm hn k,(continuous_iff hm hn k).mp e.symm.continuous,
    (left_iff hn h k).mp e.symm_apply_apply,(left_iff hm k h).mp e.apply_symm_apply⟩

theorem topIso_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    TopIso a (disk n) (disk m) ↔ ∃ e : B n ≃ₜ B m, ∀ x, a (point x) = point (e x) := by
  constructor
  · intro ha
    obtain ⟨b,hb,l,r⟩ := ha.inverse_exists
    obtain ⟨f,h⟩ := recover_map hn hm ha.maps
    obtain ⟨g,k⟩ := recover_map hm hn hb.maps
    exact ⟨⟨⟨f,g,(left_iff hn h k).mpr l,(left_iff hm k h).mpr r⟩,
      (continuous_iff hn hm h).mpr ha.continuous,(continuous_iff hm hn k).mpr hb.continuous⟩,h⟩
  · rintro ⟨e,h⟩
    exact realize_homeo hn hm h

theorem realize_diff (hn : n ≤ 10) (hm : m ≤ 10)
    (hd : Diffeomorphism e) (h : ∀ x, a (point x) = point (e x)) :
    IsDiff a (disk n) (disk m) := by
  have k := express_apply hm e.symm
  have top := realize_homeo hn hm h
  exact ⟨⟨top.maps,(smooth_iff hn hm h).mp hd.1,express e.symm,
    (left_iff hn h k).mp e.symm_apply_apply,
    ((smooth_iff hm hn k).mp hd.2).mono top.maps.image_subset⟩,top.onto⟩

theorem diff_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    IsDiff a (disk n) (disk m) ↔
      ∃ e : B n ≃ₜ B m, Diffeomorphism e ∧ ∀ x, a (point x) = point (e x) := by
  constructor
  · intro ha
    obtain ⟨b,hb,l,r⟩ := ha.inverse_exists
    obtain ⟨f,h⟩ := recover_map hn hm ha.maps
    obtain ⟨g,k⟩ := recover_map hm hn hb.maps
    exact ⟨⟨⟨f,g,(left_iff hn h k).mpr l,(left_iff hm k h).mpr r⟩,
      (continuous_iff hn hm h).mpr ha.top.continuous,
      (continuous_iff hm hn k).mpr hb.top.continuous⟩,
      ⟨(smooth_iff hn hm h).mpr ha.smooth,(smooth_iff hm hn k).mpr hb.smooth⟩,h⟩
  · rintro ⟨e,hd,h⟩
    exact realize_diff hn hm hd h

theorem Diffeomorphism.boundary {e : B (n+1) ≃ₜ B (n+1)}
    (hd : Diffeomorphism e) (hn : n < 10) : e '' face (n+1) = face (n+1) := by
  have h := express_apply hn e
  apply (mark_iff hn h _ _).mpr
  rw [face_image hn,← edge_disk n]
  exact (realize_diff hn hn hd h).image_edge (n+1)

/-- An arbitrary diffeomorphism of the ambient disk carrying the two supports. -/
def PairDiff (L : ι → Set (B n)) (K : κ → Set (B n)) : Prop :=
  ∃ e : B n ≃ₜ B n, Diffeomorphism e ∧ e '' (⋃ i, L i) = ⋃ i, K i

theorem pair_iff (hn : n ≤ 10) (L : ι → Set (B n)) (K : κ → Set (B n)) :
    PairDiff L K ↔ Brunnian.PairDiff (disk n) (marks L) (marks K) := by
  have eq {e : B n ≃ₜ B n} {f : V → V} (h : ∀ x, f (point x) = point (e x)) :
      e '' (⋃ i, L i) = ⋃ i, K i ↔ f '' (⋃ i, marks L i) = ⋃ i, marks K i := by
    rw [mark_iff hn h,image_iUnion (f := point) (s := L),image_iUnion (f := point) (s := K)]
    rfl
  constructor
  · rintro ⟨e,hd,he⟩
    have h := express_apply hn e
    exact ⟨_,realize_diff hn hn hd h,(eq h).mp he⟩
  · rintro ⟨f,hf,he⟩
    obtain ⟨e,hd,h⟩ := (diff_iff hn hn).mp hf
    exact ⟨e,hd,(eq h).mpr he⟩

end Brunnian.StandardDisk
