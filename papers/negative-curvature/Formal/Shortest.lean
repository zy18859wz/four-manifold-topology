module

public import Formal.ProperLift
public import Formal.Moving
public import Formal.SegmentChoice

@[expose] public section
noncomputable section
namespace Niu

variable {G X : Type} [Group G] [MetricSpace X]

namespace Axis
variable {ρ : G →* (X ≃ₜ X)} {g : G} {c : ℝ → X} {L : ℝ}

theorem orbit (a : Axis ρ g c L) (n : ℕ) : ρ (g ^ n) (c 0) = c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Homeomorph.mul_apply, ih, a.shift, Nat.cast_succ]

theorem iterated_displacement (hi : Isometry (ρ g)) (x : X) (n : ℕ) :
    dist x (ρ (g^n) x) ≤ (n:ℝ) * dist x (ρ g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Homeomorph.mul_apply, Nat.cast_succ]
    apply (dist_triangle x (ρ g x) _).trans
    rw [hi.dist_eq]
    linarith

/-- A line on which g translates realizes the least displacement.
Compare the two orbits for arbitrarily many iterations. -/
theorem realizes (a : Axis ρ g c L) (hi : ∀ h, Isometry (ρ h)) (x : X) :
    L ≤ dist x (ρ g x) := by
  by_contra! h
  have hd : 0 < L - dist x (ρ g x) := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * dist (c 0) x / (L - dist x (ρ g x)))
  have hlarge := (div_lt_iff₀ hd).mp hn
  have h₁ := dist_triangle (c 0) x (ρ (g^n) (c 0))
  have h₂ := dist_triangle x (ρ (g^n) x) (ρ (g^n) (c 0))
  rw [a.orbit, a.line, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at h₁
  rw [(hi _).dist_eq, dist_comm x (c 0)] at h₂
  rw [a.orbit] at h₂
  linarith [iterated_displacement (hi g) x n]

end Axis

namespace Deck
variable {M : Type} [TopologicalSpace M] (d : Deck G M X)

theorem finite_moves [ProperSpace X] {K : Set X} (hK : IsCompact K) (R : ℝ) :
    {g : G | g ≠ 1 ∧ ∃ x ∈ K, dist x (d.ρ g x) ≤ R}.Finite := by
  apply (d.proper K (Metric.cthickening R K) hK hK.cthickening).subset
  rintro g ⟨_,x,hx,he⟩
  exact ⟨x,hx,Metric.mem_cthickening_of_dist_le _ _ _ _ hx ((dist_comm _ _).trans_le he)⟩

/-- The global minimum is attained among finitely many labels over one compact set.
Projection to a compact set changes a deck element by conjugation, which preserves
the test that it is nonidentity. -/
theorem least_displacement [ProperSpace X] (moving : ∃ k : G, k ≠ 1)
    (hi : ∀ g, Isometry (d.ρ g)) (hk : CocompactDeck d.ρ) :
    ∃ (g : G) (w : X), g ≠ 1 ∧ ∀ h : G, h ≠ 1 → ∀ x, dist w (d.ρ g w) ≤ dist x (d.ρ h x) := by
  obtain ⟨k,hk'⟩ := moving
  obtain ⟨K,hK,cover⟩ := hk
  let := d.universal
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨_, y, hy, _⟩ := cover z
  let R := dist y (d.ρ k y)
  let T := {g : G | g ≠ 1 ∧ ∃ x ∈ K, dist x (d.ρ g x) ≤ R}
  have hT : T.Finite := d.finite_moves hK R
  have hkT : k ∈ T := ⟨hk',y,hy,le_rfl⟩
  choose w hw hmin using fun g : G => hK.exists_isMinOn ⟨y,hy⟩
    (continuous_id.dist (d.ρ g).continuous).continuousOn
  obtain ⟨g,hg,hgmin⟩ := Set.exists_min_image T (fun u => dist (w u) (d.ρ u (w u))) hT ⟨k,hkT⟩
  have bound (u : G) (hu : u ∈ T) (p : X) (hp : p ∈ K) :
      dist (w g) (d.ρ g (w g)) ≤ dist p (d.ρ u p) :=
    (hgmin _ hu).trans (isMinOn_iff.mp (hmin u) _ hp)
  refine ⟨g,w g,hg.1,?_⟩
  intro h hh x
  obtain ⟨a,p,hp,rfl⟩ := cover x
  let u := a⁻¹ * h * a
  have hu : u ≠ 1 := by
    intro e
    apply hh
    calc
      h = a * u * a⁻¹ := by unfold u; group
      _ = 1 := by rw [e]; group
  have hd : d.ρ h (d.ρ a p) = d.ρ a (d.ρ u p) := by
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul]
    have : h*a = a*u := by unfold u; group
    rw [this]
  rw [hd, (hi a).dist_eq]
  rcases le_total (dist p (d.ρ u p)) R with he|he
  · exact bound u ⟨hu,p,hp,he⟩ p hp
  · exact (bound k hkT y hy).trans he

theorem shortest [ProperSpace X] (moving : ∃ k : G, k ≠ 1)
    (hi : ∀ g, Isometry (d.ρ g)) (hk : CocompactDeck d.ρ) (ha : ExistsAxes d.ρ) :
    ∃ g c L, ShortestAxis d.ρ g c L := by
  obtain ⟨g,x,hn,hl⟩ := d.least_displacement moving hi hk
  obtain ⟨c,L,hc⟩ := ha g hn
  exact ⟨g,c,L,hc,fun h hh y => (hc.realizes hi x).trans (hl h hh y)⟩

end Deck

end Niu
