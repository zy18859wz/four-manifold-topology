module

public import Niu

@[expose] public section
noncomputable section
namespace Niu

/-! Translation axes in the lifted metric. The external axis facts are
existence and uniqueness as a set. Global minimization is proved in Shortest. -/

variable {G X M : Type} [Group G] [MetricSpace X]

/-- An isometric geodesic line of speed L, with the deck element advancing one period. -/
structure Axis (ρ : G →* (X ≃ₜ X)) (g : G) (c : ℝ → X) (L : ℝ) : Prop where
  pos : 0 < L
  line : ∀ s t, dist (c s) (c t) = L * |s - t|
  shift : ∀ t, ρ g (c t) = c (t + 1)

/-- E2's axis existence clause, without minimality or uniqueness. -/
def ExistsAxes (ρ : G →* (X ≃ₜ X)) : Prop :=
  ∀ g ≠ (1 : G), ∃ c L, Axis ρ g c L

/-- The lifted shortest geodesic, with the lower bound applied to every
segment which projects to an essential closed loop. -/
structure ShortestAxis (ρ : G →* (X ≃ₜ X)) (g : G) (c : ℝ → X) (L : ℝ) : Prop
    extends Axis ρ g c L where
  minimal : ∀ h : G, h ≠ 1 → ∀ x : X, L ≤ dist x (ρ h x)

/-- Only uniqueness of images is used. There is no canonical origin on an axis. -/
def UniqueAxes (ρ : G →* (X ≃ₜ X)) : Prop :=
  ∀ (h : G), h ≠ 1 → ∀ (a b : ℝ → X) (l m : ℝ),
    Axis ρ h a l → Axis ρ h b m → Set.range a = Set.range b

namespace ShortestAxis

variable {ρ : G →* (X ≃ₜ X)} {g : G} {c : ℝ → X} {L : ℝ}
variable (a : ShortestAxis ρ g c L)
include a

theorem injective : Function.Injective c := by
  intro x y he
  have h : L * |x - y| = 0 := by rw [← a.line, he, dist_self]
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h).resolve_left a.pos.ne'))

theorem continuous : Continuous c := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, a.pos.le⟩) ?_).continuous
  intro x y
  rw [a.line, Real.dist_eq]
  exact le_rfl

theorem ne_one : g ≠ 1 := by
  intro he
  have h := a.shift 0
  rw [he, map_one, Homeomorph.one_apply] at h
  have := a.injective h
  linarith

theorem shift_int (n : ℤ) (t : ℝ) : ρ (g ^ n) (c t) = c (t + n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul, Homeomorph.mul_apply, ih, a.shift]
    push_cast
    ring_nf
  | pred n ih =>
    apply (ρ g).injective
    have hg (k : ℤ) : g * g ^ k = g ^ (1 + k) := by rw [zpow_add, zpow_one]
    rw [← Homeomorph.mul_apply, ← map_mul, hg, show 1 + (-(n : ℤ) - 1) = -n by omega,
      ih, a.shift]
    push_cast
    ring_nf

/-- If any translate of the line meets the line, that translate is an
integral period. The floor reduction uses minimality on just one segment. -/
theorem hit {h : G} {t s : ℝ} (he : ρ h (c t) = c s) :
    ∃ n : ℤ, h = g ^ n ∧ s = t + n := by
  let n : ℤ := ⌊s - t⌋
  have hsmall : g ^ (-n) * h = 1 := by
    by_contra hne
    have hd := a.minimal _ hne (c t)
    rw [map_mul, Homeomorph.mul_apply, he, a.shift_int, a.line] at hd
    have hdiff : t - (s + ↑(-n)) = -Int.fract (s-t) := by
      rw [Int.cast_neg, Int.fract]
      dsimp only [n]
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (Int.fract_nonneg _)] at hd
    exact (not_lt_of_ge hd) (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (s - t)) a.pos)
  rw [zpow_neg] at hsmall
  have hh := (inv_mul_eq_one.mp hsmall).symm
  refine ⟨n, hh, a.injective ?_⟩
  rw [← he, hh, a.shift_int]

theorem projection (p : X → M) (hfib : ∀ x y, p x = p y ↔ ∃ h, ρ h x = y)
    (s t : ℝ) : p (c s) = p (c t) ↔ ∃ n : ℤ, s = t + n := by
  rw [eq_comm, hfib]
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨n, _, hd⟩ := a.hit he
    exact ⟨n, hd⟩
  · rintro ⟨n, rfl⟩
    exact ⟨g ^ n, a.shift_int n t⟩

theorem stabilizer (h : G) :
    (ρ h) '' Set.range c = Set.range c ↔ h ∈ Subgroup.zpowers g := by
  constructor
  · intro he
    have h0 : ρ h (c 0) ∈ Set.range c := he ▸
      (show ρ h (c 0) ∈ ρ h '' Set.range c from ⟨c 0, ⟨0, rfl⟩, rfl⟩)
    obtain ⟨s, hs⟩ := h0
    obtain ⟨n, hn, _⟩ := a.hit hs.symm
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, hn.symm⟩
  · intro hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, (a.shift_int n t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨c (t - n), ⟨_, rfl⟩, by rw [a.shift_int, sub_add_cancel]⟩

theorem power_axis {n : ℤ} (hn : n ≠ 0) :
    Axis ρ (g^n) (fun t => c (n * t)) (L * |(n : ℝ)|) where
  pos := mul_pos a.pos (abs_pos.mpr (by exact_mod_cast hn))
  line s t := by rw [a.line, ← mul_sub, abs_mul, mul_assoc]
  shift t := by rw [a.shift_int, mul_add, mul_one]

omit [Group G] [MetricSpace X] a in
private theorem power_range {n : ℤ} (hn : n ≠ 0) :
    Set.range (fun t : ℝ => c (n * t)) = Set.range c := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t / n, by dsimp; rw [mul_div_cancel₀ _ (by exact_mod_cast hn)]⟩

theorem malnormal (hu : UniqueAxes ρ) (hi : ∀ h, Isometry (ρ h)) :
    Malnormal (Subgroup.zpowers g) := by
  intro x z hz hne hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hn : n ≠ 0 := by rintro rfl; simp at hne
  have hgm : g ^ m ≠ 1 := by simpa [hm] using hne
  have hm0 : m ≠ 0 := by rintro rfl; simp at hgm
  let b := fun t : ℝ => c (n * t)
  have hb : Axis ρ (g^n) b (L * |(n : ℝ)|) := a.power_axis hn
  have hconj : Axis ρ (g^m) (ρ x ∘ b) (L * |(n : ℝ)|) := by
    refine ⟨hb.pos, fun s t => ?_, fun t => ?_⟩
    · exact ((hi x).dist_eq _ _).trans (hb.line s t)
    · simp only [Function.comp_apply]
      rw [← Homeomorph.mul_apply, ← map_mul, hm, inv_mul_cancel_right, map_mul,
        Homeomorph.mul_apply, hb.shift]
  have he := hu _ hgm _ _ _ _ hconj (a.power_axis hm0)
  rw [Set.range_comp, show Set.range b = Set.range c from power_range hn,
    power_range hm0] at he
  exact (a.stabilizer x).mp he

/-- The projected geodesic induces a genuine embedding of the unit circle. -/
theorem embedded [TopologicalSpace M] [T2Space M] (p : X → M) (hp : Continuous p)
    (hfib : ∀ x y, p x = p y ↔ ∃ h, ρ h x = y) :
    ∃ e : AddCircle (1 : ℝ) → M, Topology.IsEmbedding e ∧
      ∀ t : ℝ, e (t : AddCircle (1 : ℝ)) = p (c t) := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hq : Function.Surjective q := fun x => QuotientAddGroup.mk_surjective x
  have hQ := (AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap hq
  choose r hr using hq
  have eq (x y : ℝ) : p (c x) = p (c y) ↔ q x = q y := by
    rw [a.projection p hfib]
    unfold q
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
    exact exists_congr fun _ => by constructor <;> intro h <;> linarith
  let e := fun x => p (c (r x))
  have he (x : ℝ) : e (q x) = p (c x) := (eq _ _).mpr (hr _)
  refine ⟨e, ?_, he⟩
  have hc : Continuous e := hQ.continuous_iff.mpr (by
    change Continuous (e ∘ q)
    rw [show e ∘ q = p ∘ c from funext he]
    exact hp.comp a.continuous)
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  exact (hr x).symm.trans (((eq _ _).mp hxy).trans (hr y))

end ShortestAxis

end Niu
