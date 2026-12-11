import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Concrete local coordinates of Lemma 4.1. The angular coordinate is
the actual quotient of the real line by the integers. No assertion here
identifies these coordinates with a neighbourhood in an arbitrary manifold. -/

namespace SurfaceConcordance.Band

noncomputable section

/-- The subgroup defining the restriction of the surface-subgroup cover to
the band, once the based core and the marking have been identified. -/
theorem core_intersection {G : Type*} [Group G] (H : Subgroup G) (t : G)
    (hcore : t ∉ H) (hboundary : t ^ (2 : ℕ) ∈ H) :
    Subgroup.zpowers t ⊓ H = Subgroup.zpowers (t ^ (2 : ℕ)) := by
  have hpow (k : ℤ) : t ^ (2 * k) = (t ^ (2 : ℕ)) ^ k := by
    calc
      _ = (t ^ ((2 : ℕ) : ℤ)) ^ k := zpow_mul _ _ _
      _ = _ := by rw [zpow_natCast]
  ext a
  constructor
  · rintro ⟨hm,hmem⟩
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
    obtain ⟨k,hk | hk⟩ := Int.even_or_odd' m
    · exact Subgroup.mem_zpowers_iff.mpr ⟨k, hk ▸ (hpow k).symm⟩
    · rw [hk, zpow_add, hpow, zpow_one] at hmem
      exact (hcore ((H.mul_mem_cancel_left (H.zpow_mem hboundary k)).mp hmem)).elim
  · rintro ⟨k,rfl⟩
    exact ⟨⟨2 * k,hpow k⟩,H.zpow_mem hboundary k⟩

abbrev Chart := UnitAddCircle × ℝ × ℝ × ℝ
abbrev Cylinder := UnitAddCircle × ℝ
def half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

theorem half_add_half : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add]
  norm_num [AddCircle.coe_period]

theorem half_ne_zero : half ≠ 0 := by
  have h : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  exact fun e => (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico h).1 e)

/-- Deck formula on coordinates extending the tubular neighbourhood. -/
def deck (p : Chart) : Chart := (p.1 + half, -p.2.1, -p.2.2.1, p.2.2.2)

theorem deck_involutive : Function.Involutive deck := by
  rintro ⟨x,s,u,v⟩
  simp [deck, add_assoc, half_add_half]

theorem deck_free (p : Chart) : deck p ≠ p := by
  intro e
  have h : p.1 + half = p.1 := congrArg Prod.fst e
  exact half_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

/-- Equation (4.1), extended in s and time so it restricts along the edges
of the parameter rectangle without any piecewise formulas. -/
def liftMove (χ : ℝ → ℝ) (r ε L : ℝ) (p : Cylinder) : Chart :=
  (p.1, p.2, r * (1 - 2 * L * χ p.2), ε * L * χ p.2 * p.2)

theorem liftMove_injective (χ : ℝ → ℝ) (r ε L : ℝ) :
    Function.Injective (liftMove χ r ε L) :=
  fun _ _ h => congrArg (fun p : Chart => (p.1, p.2.1)) h

theorem liftMove_isEmbedding {χ : ℝ → ℝ} (hχ : Continuous χ) (r ε L : ℝ) :
    Topology.IsEmbedding (liftMove χ r ε L) := by
  apply Topology.IsEmbedding.of_leftInverse
    (g := liftMove χ r ε L) (f := fun p : Chart => (p.1, p.2.1))
  · exact fun _ => rfl
  · fun_prop
  · unfold liftMove
    fun_prop

theorem liftMove_initial (χ : ℝ → ℝ) (r ε : ℝ) (p : Cylinder) :
    liftMove χ r ε 0 p = (p.1, p.2, r, 0) := by simp [liftMove]

theorem liftMove_stationary {χ : ℝ → ℝ} {p : Cylinder}
    (hχ : χ p.2 = 0) (r ε L : ℝ) :
    liftMove χ r ε L p = (p.1, p.2, r, 0) := by simp [liftMove, hχ]

/-- A lift collides with the deck translate exactly at the indicated time,
on the middle circle, at the half-rotated angular coordinate. -/
theorem collision_iff {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (L : ℝ) (p q : Cylinder) :
    liftMove χ r ε L q = deck (liftMove χ r ε L p) ↔
      L = 1 / 2 ∧ p.2 = 0 ∧ q = (p.1 + half, 0) := by
  obtain ⟨x,s⟩ := p
  obtain ⟨y,z⟩ := q
  constructor
  · intro e
    have hx : y = x + half := congrArg Prod.fst e
    have hs : z = -s := congrArg (fun k : Chart => k.2.1) e
    have hu : r * (1 - 2 * L * χ z) = -(r * (1 - 2 * L * χ s)) :=
      congrArg (fun k : Chart => k.2.2.1) e
    have hv : ε * L * χ z * z = ε * L * χ s * s :=
      congrArg (fun k : Chart => k.2.2.2) e
    subst z
    rw [evenχ] at hu hv
    have hu' : r * (1 - 2 * L * χ s) = 0 := by linarith only [hu]
    have hLχ : L * χ s = 1 / 2 := by
      have := (mul_eq_zero.mp hu').resolve_left hr.ne'
      linarith only [this]
    rw [mul_assoc ε L (χ s), hLχ] at hv
    have hs' : ε * s = 0 := by linarith only [hv]
    have h0 := (mul_eq_zero.mp hs').resolve_left he.ne'
    subst s
    simpa [atZero, hx] using hLχ
  · rintro ⟨hL,hs,hq⟩
    dsimp at hs hq
    subst L
    subst s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    simp [liftMove, deck, atZero]

/-- The two residuals after dividing the differences of the u and v coordinates
by their nonzero constant factors. -/
def residual (χ : ℝ → ℝ) (L s : ℝ) : ℝ × ℝ :=
  (1 - 2 * L * χ s, L * χ s * s)

/-- On the central plateau the linear part is (-2dL, ds/2) and the
remainder is exactly (0,dL*ds). -/
theorem residual_center_expansion {χ : ℝ → ℝ} (flatχ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, χ s = 1)
    (dL ds : ℝ) (hds : ds ∈ Set.Icc (-1 : ℝ) 1) :
    residual χ (1 / 2 + dL) ds = (-2 * dL, ds / 2 + dL * ds) := by
  apply Prod.ext <;> dsimp [residual] <;> rw [flatχ ds hds] <;> ring

/-- The displayed linear part has an explicit two-sided inverse. -/
def centerLinearPart : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun d := (-2 * d.1, d.2 / 2)
  invFun q := (-q.1 / 2, 2 * q.2)
  left_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> ring

/-- Orbit equivalence for the two-sheeted local model. -/
def chartSetoid : Setoid Chart where
  r p q := q = p ∨ q = deck p
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro p q (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (deck_involutive p).symm
    trans := by
      rintro p q z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (deck_involutive p) }

/-- Projection to the quotient by the actual coordinate involution. -/
def project (p : Chart) : Quotient chartSetoid := Quotient.mk _ p

theorem project_eq (p q : Chart) :
    project p = project q ↔ q = p ∨ q = deck p := Quotient.eq

/-- A free continuous involution on a Hausdorff space gives a topological
cover as soon as its two-element orbits are the fibers of a quotient map. -/
theorem covering_of_involution {E X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] (deck : E → E) (deck_involutive : Function.Involutive deck)
    (deck_free : ∀ p, deck p ≠ p) (hcont : Continuous deck) (proj : E → X)
    (hquot : Topology.IsQuotientMap proj)
    (project_eq : ∀ p q, proj p = proj q ↔ q = p ∨ q = deck p) : IsCoveringMap proj := by
  have cases₂ : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  have one_one : (1 + 1 : ZMod 2) = 0 := by decide
  let act : AddAction (ZMod 2) E := {
    vadd g p := if g = 0 then p else deck p
    zero_vadd p := by change (if (0 : ZMod 2) = 0 then p else deck p) = p; simp
    add_vadd g h p := by
      change (if g+h = 0 then p else deck p) =
        (if g = 0 then (if h = 0 then p else deck p) else deck (if h = 0 then p else deck p))
      rcases cases₂ g with rfl | rfl <;> rcases cases₂ h with rfl | rfl <;>
        simp [one_one, deck_involutive _] }
  have zeroAct (p : E) : (0 : ZMod 2) +ᵥ p = p := zero_vadd _ _
  have oneAct (p : E) : (1 : ZMod 2) +ᵥ p = deck p := by change (if (1 : ZMod 2) = 0 then p else deck p) = deck p; simp
  suffices h : IsAddQuotientCoveringMap proj (ZMod 2) from h.isCoveringMap
  refine { toIsQuotientMap := hquot, continuous_const_vadd := ?_,
           apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · intro g
    rcases cases₂ g with rfl | rfl
    · simp only [zeroAct]
      fun_prop
    · simpa only [oneAct] using hcont
  · intro e f
    rw [eq_comm, project_eq, AddAction.mem_orbit_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0,zeroAct _⟩
      · exact ⟨1,oneAct _⟩
    · rintro ⟨g,hg⟩
      rcases cases₂ g with rfl | rfl
      · exact Or.inl (hg.symm.trans (zeroAct _))
      · exact Or.inr (hg.symm.trans (oneAct _))
  · intro e
    obtain ⟨U,V,hU,hV,heU,heV,hd⟩ := t2_separation (deck_free e).symm
    refine ⟨U ∩ deck ⁻¹' V,(hU.inter (hV.preimage hcont)).mem_nhds ⟨heU,heV⟩,?_⟩
    intro g h
    rcases cases₂ g with rfl | rfl
    · rfl
    · obtain ⟨_,⟨y,hy,rfl⟩,hz⟩ := h
      exact (Set.disjoint_left.mp hd hz.1 (by change ((1 : ZMod 2) +ᵥ y) ∈ V; rw [oneAct]; exact hy.2)).elim

/-- In the local model, the coordinate projection is a topological covering.
Its two points in each fiber are given by `project_eq` and are distinct by
`deck_free`. -/
theorem project_isCoveringMap : IsCoveringMap project :=
  covering_of_involution deck deck_involutive deck_free (by unfold deck; fun_prop) project
    isQuotientMap_quotient_mk' project_eq

/-- Ordered, off-diagonal coincidence pairs for the projected formula at time L. -/
def doublePairs (χ : ℝ → ℝ) (r ε L : ℝ) : Set (Cylinder × Cylinder) :=
  {z | z.1 ≠ z.2 ∧ project (liftMove χ r ε L z.1) = project (liftMove χ r ε L z.2)}

theorem mem_doublePairs_iff {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (L : ℝ) (p q : Cylinder) :
    (p,q) ∈ doublePairs χ r ε L ↔ L = 1 / 2 ∧ p.2 = 0 ∧ q = (p.1 + half, 0) := by
  constructor
  · rintro ⟨hne,h⟩
    rcases (project_eq _ _).mp h with h | h
    · exact (hne ((liftMove_injective _ _ _ _ h).symm)).elim
    · exact (collision_iff evenχ atZero hr he L p q).mp h
  · intro h
    refine ⟨?_, (project_eq _ _).mpr (Or.inr ((collision_iff evenχ atZero hr he L p q).mpr h))⟩
    intro hpq
    have heq : p.1 + half = p.1 := (congrArg Prod.fst (h.2.2 ▸ hpq)).symm
    exact half_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))

/-- All projected slices away from the unique critical time are injective. -/
theorem project_liftMove_injective {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s)
    (atZero : χ 0 = 1) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) {L : ℝ}
    (hL : L ≠ 1 / 2) : Function.Injective (project ∘ liftMove χ r ε L) := by
  intro p q h
  by_contra hne
  have hpair : (p,q) ∈ doublePairs χ r ε L := ⟨hne,h⟩
  exact hL ((mem_doublePairs_iff evenχ atZero hr he L p q).1 hpair).1

/-- The ordered double locus at the exceptional time, with its subspace topology,
is the angular circle. This also gives connectedness, while the swap formula
below identifies the action on the two preimages. -/
def orderedCircle {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    UnitAddCircle ≃ₜ doublePairs χ r ε (1 / 2) where
  toFun x := ⟨((x,0),(x + half,0)), (mem_doublePairs_iff evenχ atZero hr he _ _ _).2
    ⟨rfl,rfl,rfl⟩⟩
  invFun z := z.1.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨x,s⟩,q⟩,h⟩
    obtain ⟨_,hs,rfl⟩ := (mem_doublePairs_iff evenχ atZero hr he _ _ _).mp h
    dsimp at hs
    subst s
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem doublePairs_pathConnected {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s)
    (atZero : χ 0 = 1) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    PathConnectedSpace (doublePairs χ r ε (1 / 2)) :=
  (orderedCircle evenχ atZero hr he).pathConnectedSpace

theorem orderedCircle_swap {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (x : UnitAddCircle) :
    (orderedCircle evenχ atZero hr he (x + half)).1 =
      (orderedCircle evenχ atZero hr he x).1.swap := by
  simp [orderedCircle, add_assoc, half_add_half, Prod.swap]

end
end SurfaceConcordance.Band
