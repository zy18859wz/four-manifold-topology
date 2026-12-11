import SurfaceConcordance.OrientedTransverse

/-! The sign line of the ordering cover, with the product quotient topology.
A choice of one open sheet gives a product chart. The frame bundle for the
absolute value norm is homeomorphic over the base to the ordering cover. -/
noncomputable section
namespace SurfaceConcordance.SignLine
open Set Topology
variable {M Y : Type*} {A : M → Y}

def flip (p : OrderedDouble A × ℝ) : OrderedDouble A × ℝ := (p.1.swap,-p.2)

@[simp] theorem flip_flip (p : OrderedDouble A × ℝ) : flip (flip p) = p := by simp [flip]

def relation (A : M → Y) : Setoid (OrderedDouble A × ℝ) where
  r p q := p = q ∨ flip p = q
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro p q (rfl|h)
      · exact Or.inl rfl
      · exact Or.inr (by rw [← h,flip_flip])
    trans := by
      rintro p q u (rfl|rfl) h
      · exact h
      · rcases h with rfl|rfl
        · exact Or.inr rfl
        · exact Or.inl (flip_flip _).symm }

abbrev Total (A : M → Y) := Quotient (relation A)

def mk (p : OrderedDouble A × ℝ) : Total A := Quotient.mk _ p

theorem mk_eq (p q : OrderedDouble A × ℝ) : mk p = mk q ↔ p = q ∨ flip p = q := Quotient.eq

theorem change_sheet (z : OrderedDouble A) (r : ℝ) : mk (z,r) = mk (z.swap,-r) :=
  (mk_eq _ _).mpr (Or.inr rfl)

theorem same_sheet (z : OrderedDouble A) {r s : ℝ} : mk (z,r) = mk (z,s) ↔ r = s := by
  rw [mk_eq]
  exact ⟨fun e => congrArg Prod.snd (e.resolve_right (fun h => z.swap_ne (congrArg Prod.fst h))),
    fun h => Or.inl (by rw [h])⟩

def projection : Total A → UnorderedDouble A :=
  Quotient.lift (fun p => forgetOrder p.1) (by
    rintro p q (rfl|rfl)
    · rfl
    · exact (forgetOrder_eq_iff _ _).mpr (Or.inr rfl))

def length : Total A → ℝ :=
  Quotient.lift (fun p => |p.2|) (by
    rintro p q (rfl|rfl)
    · rfl
    · exact (abs_neg _).symm)

/-- Two frames over the same point have transition function +1 or −1. -/
theorem transition (q r : OrderedDouble A) (h : forgetOrder q = forgetOrder r) :
    (∀ t : ℝ, mk (q,t) = mk (r,t)) ∨ (∀ t : ℝ, mk (q,t) = mk (r,-t)) := by
  rcases (forgetOrder_eq_iff _ _).mp h with rfl|rfl
  · exact Or.inl (fun _ => rfl)
  · exact Or.inr (change_sheet _)

variable [TopologicalSpace M]

theorem continuous_mk : Continuous (mk (A:=A)) := continuous_quot_mk

theorem continuous_projection : Continuous (projection (A:=A)) :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_fst)

theorem continuous_length : Continuous (length (A:=A)) :=
  continuous_quot_lift _ continuous_snd.abs

theorem open_mk : IsOpenMap (mk (A:=A)) := by
  intro U hU
  have q : IsQuotientMap (mk (A:=A)) := isQuotientMap_quot_mk
  have sat : mk ⁻¹' (mk '' U) = U ∪ flip ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨r,hr,eq⟩
      rcases (mk_eq _ _).mp eq.symm with h|h
      · exact Or.inl (h.symm ▸ hr)
      · exact Or.inr (show flip p ∈ U from h.symm ▸ hr)
    · rintro (h|h)
      · exact ⟨p,h,rfl⟩
      · exact ⟨flip p,h,(mk_eq _ _).mpr (Or.inr (flip_flip p))⟩
  rw [← q.isCoinducing.isOpen_preimage,sat]
  exact hU.union (hU.preimage ((OrderedDouble.continuous_swap.comp continuous_fst).prodMk
    continuous_snd.neg))

def chart (U : Set (OrderedDouble A)) (z : U × ℝ) : Total A := mk (z.1.val,z.2)

theorem chart_open {U : Set (OrderedDouble A)} (hU : IsOpen U) (inj : InjOn forgetOrder U) :
    IsOpenEmbedding (chart U) := by
  let g := Prod.map (Subtype.val : U → OrderedDouble A) (id : ℝ → ℝ)
  have eg : IsOpenEmbedding g := hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_mk.comp eg.continuous) ?_
    (open_mk.comp eg.isOpenMap)
  intro x y eq
  rcases (mk_eq (g x) (g y)).mp eq with e|e
  · exact eg.injective e
  · have h : x.1.val.swap = y.1.val := congrArg Prod.fst e
    have w := inj x.1.property y.1.property ((forgetOrder_eq_iff _ _).mpr (Or.inr h))
    exact (x.1.val.swap_ne (h.trans w.symm)).elim

omit [TopologicalSpace M] in
theorem chart_range (U : Set (OrderedDouble A)) :
    range (chart U) = projection ⁻¹' (forgetOrder '' U) := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,z.1.property,rfl⟩
  · obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep t
    rintro ⟨u,hu,e⟩
    rcases (forgetOrder_eq_iff q u).mp e.symm with rfl|rfl
    · exact ⟨(⟨q,hu⟩,r),rfl⟩
    · exact ⟨(⟨q.swap,hu⟩,-r),(change_sheet q r).symm⟩

/-- A neighborhood of each base point is parametrized by one open sheet,
and the same sheet times the full real line parametrizes its preimage. -/
theorem local_products [T2Space M] (u : UnorderedDouble A) :
    ∃ U : Set (OrderedDouble A), IsOpen U ∧ u ∈ forgetOrder '' U ∧
      IsOpenEmbedding (fun q : U => forgetOrder q.val) ∧ IsOpenEmbedding (chart U) ∧
      range (chart U) = projection ⁻¹' (forgetOrder '' U) ∧
      ∀ z : U × ℝ, projection (chart U z) = forgetOrder z.1.val := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  have cp := OrderedDouble.isCoveringMap_forgetOrder (A:=A)
  obtain ⟨U,op,h,inj⟩ := cp.isLocalHomeomorph.isLocallyInjective q
  refine ⟨U,op,⟨q,h,rfl⟩,?_,chart_open op inj,chart_range U,fun _ => rfl⟩
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cp.continuous.comp continuous_subtype_val)
    (fun a b e => Subtype.ext (inj a.property b.property e))
    (cp.isOpenMap.comp op.isOpenEmbedding_subtypeVal.isOpenMap)

abbrev UnitFrames (A : M → Y) := {t : Total A // length t = 1}

def frame (q : OrderedDouble A) : UnitFrames A := ⟨mk (q,1),abs_one⟩

omit [TopologicalSpace M] in
theorem frame_injective : Function.Injective (frame (A:=A)) := by
  intro q r e
  rcases (mk_eq (q,1) (r,1)).mp (congrArg Subtype.val e) with h|h
  · exact congrArg Prod.fst h
  · have bad : (-1:ℝ) = 1 := congrArg Prod.snd h
    norm_num at bad

omit [TopologicalSpace M] in
theorem frame_surjective : Function.Surjective (frame (A:=A)) := by
  rintro ⟨u,hu⟩
  obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep u
  change |r| = 1 at hu
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu with rfl|rfl
  · exact ⟨q,rfl⟩
  · exact ⟨q.swap,Subtype.ext (by
      change mk (q.swap,1) = mk (q,-1)
      simpa using change_sheet q.swap 1)⟩

theorem continuous_frame : Continuous (frame (A:=A)) :=
  (continuous_mk.comp (continuous_id.prodMk continuous_const)).subtype_mk _

theorem open_frame : IsOpenMap (frame (A:=A)) := by
  intro U hU
  have e : frame '' U =
      (Subtype.val : UnitFrames A → Total A) ⁻¹' (mk '' (U ×ˢ Ioi (0:ℝ))) := by
    ext u
    obtain ⟨q,rfl⟩ := frame_surjective u
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨(r,1),⟨hr,show (0:ℝ) < 1 from zero_lt_one⟩,congrArg Subtype.val h⟩
    · rintro ⟨⟨r,t⟩,⟨hr,ht⟩,e⟩
      rcases (mk_eq (q,1) (r,t)).mp e.symm with h|h
      · have he : q = r := congrArg Prod.fst h
        exact ⟨q,he.symm ▸ hr,rfl⟩
      · have bad : (-1:ℝ) = t := congrArg Prod.snd h
        have pos : 0 < t := ht
        exact (show False by rw [← bad] at pos; norm_num at pos).elim
  rw [e]
  exact (open_mk _ (hU.prod isOpen_Ioi)).preimage continuous_subtype_val

def frameHomeo (A : M → Y) : OrderedDouble A ≃ₜ UnitFrames A :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_frame frame_injective
    open_frame).isEmbedding.toHomeomorphOfSurjective frame_surjective

theorem frame_over (q : OrderedDouble A) :
    projection ((frameHomeo A q).val) = forgetOrder q := rfl

end SurfaceConcordance.SignLine
