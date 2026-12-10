import EmbeddedSurfaces.Geometry.Targets
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-! The two punctures in the ordered simplex boundary.  We measure distance from the
opposite facet by weight zero and distance from the other cone by the least tail weight. -/

noncomputable section
open EmbeddedSurfaces.Geometry Convexity Set Finset ContinuousMap unitInterval

namespace IndependentOrientation.Cover

abbrev S (n : ℕ) := {s : Simplex n // ∃ i, s.weights i = 0}

/-- First member of the ordered cover, deleting vertex zero. -/
def U (k : ℕ) : Set (S (k+1)) := {s | s.val.weights 0 < 1}

/-- Second member, deleting the barycenter of face zero. -/
def V (k : ℕ) : Set (S (k+1)) :=
  {s | ∃ i : Fin (k+1), s.val.weights i.succ < 1 / ((k:ℝ)+1)}

variable {k : ℕ}

theorem isOpen_U (k : ℕ) : IsOpen (U k) :=
  isOpen_lt ((StdSimplex.continuous_weights_apply ℝ _).comp continuous_subtype_val) continuous_const

theorem isOpen_V (k : ℕ) : IsOpen (V k) := by
  unfold V
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_lt
    ((StdSimplex.continuous_weights_apply ℝ _).comp continuous_subtype_val) continuous_const

private theorem sumTail (x : Simplex (k+1)) :
    ∑ i : Fin (k+1), x.weights i.succ = 1-x.weights 0 := by
  have h := x.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  linarith

theorem union_eq_univ (k : ℕ) : U k ∪ V k = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := x.property
  cases i using Fin.cases with
  | zero => left; change x.val.weights 0 < 1; linarith
  | succ i =>
    right
    exact ⟨i, by rw [hi]; positivity⟩

private def mkSimplex {n : ℕ} (w : Fin (n+1) → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := nonneg
  total := by rwa [Finsupp.equivFunOnFinite_symm_sum]

private theorem cont_simplex {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Simplex n}
    (hf : ∀ i, Continuous (fun x => (f x).weights i)) : Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr (continuous_pi hf)

private theorem simplex_ext {n : ℕ} {x y : Simplex n}
    (h : ∀ i, x.weights i = y.weights i) : x = y :=
  StdSimplex.weights_inj.mp (Finsupp.ext h)

/-- The affine inclusion of the facet opposite zero. -/
def face (x : Simplex k) : Simplex (k+1) :=
  mkSimplex (Fin.cons 0 x.weights) (Fin.forall_fin_succ.mpr ⟨le_rfl, x.nonneg⟩)
    (by simp [Fin.sum_univ_succ, x.total_of_fintype])

@[simp] theorem face_zero (x : Simplex k) : (face x).weights 0 = 0 := rfl
@[simp] theorem face_succ (x : Simplex k) (i) : (face x).weights i.succ = x.weights i := rfl

@[fun_prop] theorem cont_face : Continuous (face (k:=k)) := by
  apply cont_simplex
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact StdSimplex.continuous_weights_apply ℝ i

/-- Projection away from vertex zero onto its opposite facet. -/
def dropHead (x : U k) : Simplex k :=
  mkSimplex (fun i => x.val.val.weights i.succ / (1-x.val.val.weights 0))
    (fun i => div_nonneg (x.val.val.nonneg _) (sub_pos.mpr x.property).le)
    (by rw [← Finset.sum_div, sumTail, div_self (sub_pos.mpr x.property).ne'])

@[simp] theorem dropHead_apply (x : U k) (i) :
    (dropHead x).weights i = x.val.val.weights i.succ / (1-x.val.val.weights 0) := rfl

private theorem wCont {n : ℕ} {P : Set (S n)} (i : Fin (n+1)) :
    Continuous (fun x : P => x.val.val.weights i) :=
  (StdSimplex.continuous_weights_apply ℝ i).comp (continuous_subtype_val.comp continuous_subtype_val)

@[fun_prop] theorem continuous_dropHead : Continuous (dropHead (k:=k)) :=
  cont_simplex fun i => (wCont i.succ).div (continuous_const.sub (wCont 0))
    fun x => (sub_pos.mpr x.property).ne'

private def mix {n : ℕ} (h : I) (x y : Simplex n) : Simplex n :=
  mkSimplex (fun i => (1-(h:ℝ))*x.weights i + h*y.weights i)
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr h.property.2) (x.nonneg i))
      (mul_nonneg h.property.1 (y.nonneg i)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            x.total_of_fintype, y.total_of_fintype]; ring)

@[simp] private theorem mix_apply {n : ℕ} (h : I) (x y : Simplex n) (i) :
    (mix h x y).weights i = (1-(h:ℝ))*x.weights i + h*y.weights i := rfl

private theorem affine_lt {c a b : ℝ} (ha : a < c) (hb : b < c) (h : I) :
    (1-(h:ℝ))*a + h*b < c := by
  by_cases he : (h:ℝ) = 1
  · simpa [he] using hb
  · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne h.property.2 he)) (sub_pos.mpr ha),
      mul_nonneg h.property.1 (sub_nonneg.mpr hb.le)]

/-- A convex interpolation restricted to a subspace of the boundary along segments
known to stay in that subspace. -/
private def hom {n : ℕ} {P : Set (S n)} {X : Type*} [TopologicalSpace X] (f g : C(X,P))
    (bd : ∀ (h : I) x, ∃ i, (mix h (f x).val.val (g x).val.val).weights i = 0)
    (mem : ∀ h x, (⟨mix h (f x).val.val (g x).val.val, bd h x⟩ : S n) ∈ P) :
    f.Homotopy g where
  toFun p := ⟨⟨_, bd p.1 p.2⟩, mem p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply cont_simplex
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (((wCont i).comp f.continuous).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (((wCont i).comp g.continuous).comp continuous_snd))
  map_zero_left x := by apply Subtype.ext; apply Subtype.ext; apply simplex_ext; simp
  map_one_left x := by apply Subtype.ext; apply Subtype.ext; apply simplex_ext; simp

/-- Ordered facet inclusion into the first open set. -/
def faceToU : C(Simplex k, U k) :=
  by
  refine ⟨fun x => ⟨⟨face x, 0, rfl⟩, (show (face x).weights 0 < 1 by rw [face_zero]; exact zero_lt_one)⟩, ?_⟩
  exact (cont_face.subtype_mk _).subtype_mk _

/-- Radial projection away from vertex zero is a homotopy inverse to the facet inclusion. -/
def faceEquivU : Simplex k ≃ₕ U k where
  toFun := faceToU
  invFun := ⟨dropHead, continuous_dropHead⟩
  left_inv := by
    apply Eq.rec (motive := fun f _ => Homotopic f _) (Homotopic.refl _)
    apply ContinuousMap.ext
    intro x
    apply simplex_ext
    intro i
    change x.weights i = x.weights i / (1-0)
    simp
  right_inv := by
    refine ⟨hom _ _ (fun h x => ?_) (fun h x => ?_)⟩
    · obtain ⟨i, hi⟩ := x.val.property
      refine ⟨i, ?_⟩
      cases i using Fin.cases with
      | zero => change (1-(h:ℝ))*0 + h*x.val.val.weights 0 = 0; simp [hi]
      | succ i =>
        change (1-(h:ℝ))*(x.val.val.weights i.succ / _) + h*x.val.val.weights i.succ = 0
        simp [hi]
    · exact affine_lt (show (face (dropHead x)).weights 0 < 1 by simp) x.property h

instance contractibleU (k : ℕ) : ContractibleSpace (U k) :=
  faceEquivU.contractibleSpace_iff.mp inferInstance


private abbrev c (k : ℕ) : ℝ := (k:ℝ)+1
private theorem cpos (k : ℕ) : 0 < c k := by unfold c; positivity

/-- The least of the coordinates at vertices other than vertex zero. -/
def tailMin (x : S (k+1)) : ℝ :=
  univ.inf' univ_nonempty (fun i : Fin (k+1) => x.val.weights i.succ)

private theorem min_le (x : S (k+1)) (i : Fin (k+1)) : tailMin x ≤ x.val.weights i.succ :=
  Finset.inf'_le _ (mem_univ i)

private theorem min_attained (x : S (k+1)) : ∃ i : Fin (k+1), x.val.weights i.succ = tailMin x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i : Fin (k+1) => x.val.weights i.succ)
  exact ⟨i, hi.symm⟩

private theorem min_nonneg (x : S (k+1)) : 0 ≤ tailMin x :=
  Finset.le_inf' _ _ fun i _ => x.val.nonneg i.succ

@[fun_prop] theorem continuous_tailMin : Continuous (tailMin (k:=k)) :=
  Continuous.finset_inf'_apply univ_nonempty fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i.succ).comp continuous_subtype_val

private theorem head_or_min (x : S (k+1)) : x.val.weights 0 = 0 ∨ tailMin x = 0 := by
  obtain ⟨i, hi⟩ := x.property
  cases i using Fin.cases with
  | zero => exact Or.inl hi
  | succ i => exact Or.inr (le_antisymm ((min_le x i).trans_eq hi) (min_nonneg x))

private theorem memV (x : S (k+1)) : x ∈ V k ↔ tailMin x < 1/c k := by
  constructor
  · rintro ⟨i, hi⟩
    exact (min_le x i).trans_lt hi
  · intro h
    obtain ⟨i, hi⟩ := min_attained x
    exact ⟨i, hi ▸ h⟩

/-- The piecewise affine involution exchanging the two poles. In residual coordinates
it exchanges weight zero with the total weight of the uniform part of the tail. -/
def exchange (x : S (k+1)) : S (k+1) := by
  let w : Fin (k+2) → ℝ := Fin.cons (c k * tailMin x) (fun i : Fin (k+1) =>
    x.val.weights i.succ - tailMin x + x.val.weights 0 / c k)
  have hpos : ∀ i, 0 ≤ w i := Fin.forall_fin_succ.mpr ⟨mul_nonneg (cpos k).le (min_nonneg x),
    fun i => add_nonneg (sub_nonneg.mpr (min_le x i)) (div_nonneg (x.val.nonneg 0) (cpos k).le)⟩
  have htot : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, sum_add_distrib,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, sumTail]
    change c k * tailMin x + (1-x.val.weights 0-c k*tailMin x+c k*(x.val.weights 0/c k))=1
    field_simp [(cpos k).ne']
    ring
  refine ⟨mkSimplex w hpos htot, ?_⟩
  rcases head_or_min x with h | h
  · obtain ⟨i, hi⟩ := min_attained x
    exact ⟨i.succ, show x.val.weights i.succ-tailMin x+x.val.weights 0/c k=0 by simp [hi,h]⟩
  · exact ⟨0, show c k * tailMin x = 0 by simp [h]⟩

@[simp] theorem exchange_zero (x : S (k+1)) :
    (exchange x).val.weights 0 = c k * tailMin x := rfl

@[simp] theorem exchange_succ (x : S (k+1)) (i : Fin (k+1)) :
    (exchange x).val.weights i.succ = x.val.weights i.succ-tailMin x+x.val.weights 0/c k := rfl

@[fun_prop] theorem continuous_exchange : Continuous (exchange (k:=k)) := by
  apply Continuous.subtype_mk
  apply cont_simplex
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const.mul continuous_tailMin
  | succ i =>
    exact (((StdSimplex.continuous_weights_apply ℝ i.succ).comp continuous_subtype_val).sub
      continuous_tailMin).add
      (((StdSimplex.continuous_weights_apply ℝ 0).comp continuous_subtype_val).div_const _)

private theorem min_exchange (x : S (k+1)) : tailMin (exchange x) = x.val.weights 0/c k := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := min_attained x
    simpa [hi] using min_le (exchange x) i
  · apply Finset.le_inf'
    intro i _
    change _ ≤ (exchange x).val.weights i.succ
    rw [exchange_succ]
    linarith [min_le x i]

theorem exchange_exchange (x : S (k+1)) : exchange (exchange x) = x := by
  apply Subtype.ext
  apply simplex_ext
  intro i
  cases i using Fin.cases with
  | zero => rw [exchange_zero, min_exchange]; field_simp [(cpos k).ne']
  | succ i => simp [min_exchange, (cpos k).ne']

/-- Swapping the poles carries each open member of the ordered cover onto the other. -/
def swapOpen : U k ≃ₜ V k where
  toFun x := ⟨exchange x.val, (memV _).2 (by
    rw [min_exchange]
    exact (div_lt_div_iff_of_pos_right (cpos k)).2 x.property)⟩
  invFun x := ⟨exchange x.val, show c k * tailMin x.val < 1 by
    have h := (lt_div_iff₀ (cpos k)).1 ((memV _).1 x.property)
    rwa [mul_comm]⟩
  left_inv x := Subtype.ext (exchange_exchange _)
  right_inv x := Subtype.ext (exchange_exchange _)
  continuous_toFun := (continuous_exchange.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_exchange.comp continuous_subtype_val).subtype_mk _

instance contractibleV (k : ℕ) : ContractibleSpace (V k) :=
  swapOpen.contractibleSpace_iff.mp inferInstance


/-- The residual weight after the uniform tail and weight zero have been removed. -/
private def mass (x : S (k+1)) : ℝ := 1 - x.val.weights 0 - c k * tailMin x

private theorem mass_pos (x : ↥(U k ∩ V k)) : 0 < mass x.val := by
  rcases head_or_min x.val with h | h
  · have lt := (lt_div_iff₀ (cpos k)).mp ((memV _).mp x.property.2)
    unfold mass
    rw [h]
    linarith [mul_comm (c k) (tailMin x.val)]
  · unfold mass
    rw [h, mul_zero, sub_zero]
    exact sub_pos.mpr x.property.1

/-- From the twice-punctured boundary, subtract the minimum tail coordinate and
renormalize. The minimizing coordinate supplies a zero of the smaller simplex. -/
def project (x : ↥(U k ∩ V k)) : S k := by
  let r (i : Fin (k+1)) := (x.val.val.weights i.succ - tailMin x.val) / mass x.val
  have nonneg (i) : 0 ≤ r i := div_nonneg (sub_nonneg.mpr (min_le x.val _)) (mass_pos x).le
  have total : ∑ i, r i = 1 := by
    simp only [r, ← Finset.sum_div, sum_sub_distrib, sumTail, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact div_self (mass_pos x).ne'
  refine ⟨mkSimplex r nonneg total, ?_⟩
  obtain ⟨i, hi⟩ := min_attained x.val
  exact ⟨i, show r i = 0 by simp [r,hi]⟩

@[simp] theorem project_apply (x : ↥(U k ∩ V k)) (i) :
    (project x).val.weights i = (x.val.val.weights i.succ - tailMin x.val) / mass x.val := rfl

@[fun_prop] theorem continuous_project : Continuous (project (k:=k)) := by
  apply Continuous.subtype_mk
  apply cont_simplex
  intro i
  exact ((wCont i.succ).sub (continuous_tailMin.comp continuous_subtype_val)).div
    ((continuous_const.sub (wCont 0)).sub
      (continuous_const.mul (continuous_tailMin.comp continuous_subtype_val))) (fun x => (mass_pos x).ne')

/-- Inclusion of the equator in its inherited vertex order. -/
def equator : C(S k, ↥(U k ∩ V k)) := by
  refine ⟨fun x => ⟨⟨face x.val, 0, rfl⟩, ?_, ?_⟩, ?_⟩
  · change (0:ℝ)<1
    exact zero_lt_one
  · obtain ⟨i, hi⟩ := x.property
    exact ⟨i, show x.val.weights i < 1/c k by rw [hi]; exact one_div_pos.mpr (cpos k)⟩
  · exact ((cont_face.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private theorem min_equator (x : S k) : tailMin (equator x).val = 0 := by
  obtain ⟨i, hi⟩ := x.property
  exact le_antisymm ((min_le (equator x).val i).trans_eq hi) (min_nonneg _)

/-- The equator inclusion is a homotopy equivalence with explicit radial inverse.
The homotopy interpolates affinely, so each point of the equator remains fixed. -/
def equatorEquiv : S k ≃ₕ ↥(U k ∩ V k) where
  toFun := equator
  invFun := ⟨project, continuous_project⟩
  left_inv := by
    apply Eq.rec (motive := fun f _ => Homotopic f _) (Homotopic.refl _)
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply simplex_ext
    intro i
    change x.val.weights i = (x.val.weights i-tailMin (equator x).val) /
      (1-0-c k*tailMin (equator x).val)
    simp [min_equator]
  right_inv := by
    refine ⟨hom _ _ (fun h x => ?_) (fun h x => ?_)⟩
    · obtain ⟨i, hi⟩ := x.val.property
      refine ⟨i, ?_⟩
      cases i using Fin.cases with
      | zero => change (1-(h:ℝ))*0 + h*x.val.val.weights 0 = 0; simp [hi]
      | succ i =>
        have hm := le_antisymm ((min_le x.val i).trans_eq hi) (min_nonneg x.val)
        change (1-(h:ℝ))*((x.val.val.weights i.succ-tailMin x.val)/mass x.val) +
          h*x.val.val.weights i.succ = 0
        simp [hm,hi]
    · constructor
      · exact affine_lt (show (0:ℝ)<1 by norm_num) x.property.1 h
      · obtain ⟨i, hi⟩ := min_attained x.val
        refine ⟨i, affine_lt ?_ (hi ▸ (memV _).1 x.property.2) h⟩
        change (x.val.val.weights i.succ - tailMin x.val)/mass x.val < 1/c k
        simp [hi, cpos]


/-- The vertex removed from the first open member. -/
def apex (k : ℕ) : S (k+1) :=
  ⟨StdSimplex.single 0, (0 : Fin (k+1)).succ, by simp⟩

/-- The barycenter removed from the second open member. -/
def pole (k : ℕ) : S (k+1) := ⟨face StdSimplex.barycenter, 0, rfl⟩

theorem U_eq_apex_compl (k : ℕ) : U k = {apex k}ᶜ := by
  ext x
  change x.val.weights 0 < 1 ↔ x ≠ apex k
  constructor
  · rintro h rfl
    simpa [apex] using h
  · contrapose!
    intro h
    have hsum := sumTail x.val
    have htail : ∑ i : Fin (k+1), x.val.weights i.succ = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => x.val.nonneg _)
    have terms := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => x.val.nonneg i.succ)).1 htail
    apply Subtype.ext
    apply simplex_ext
    intro i
    cases i using Fin.cases with
    | zero => simpa [apex] using (show x.val.weights 0 = 1 by linarith)
    | succ i => simpa [apex] using terms i (mem_univ i)

private theorem exchange_apex (k : ℕ) : exchange (apex k) = pole k := by
  have h₀ : (apex k).val.weights 0 = 1 := by simp [apex]
  have hmin : tailMin (apex k) = 0 := (head_or_min _).resolve_left (by rw [h₀]; norm_num)
  apply Subtype.ext
  apply simplex_ext
  intro i
  cases i using Fin.cases with
  | zero => simp [pole, hmin]
  | succ i => rw [exchange_succ, hmin, h₀]; simp [pole, apex, StdSimplex.weights_barycenter_apply, c, one_div]

theorem V_eq_pole_compl (k : ℕ) : V k = {pole k}ᶜ := by
  ext x
  change x ∈ V k ↔ x ≠ pole k
  rw [← exchange_apex, ← Function.Injective.ne_iff ((Function.LeftInverse.injective
    (g := exchange) (f := exchange) exchange_exchange)) (x := x) (y := exchange (apex k)),
    exchange_exchange]
  change _ ↔ exchange x ∈ ({apex k}ᶜ : Set (S (k+1)))
  rw [← U_eq_apex_compl, memV]
  change tailMin x < 1/c k ↔ c k*tailMin x < 1
  rw [lt_div_iff₀ (cpos k), mul_comm]

end IndependentOrientation.Cover
