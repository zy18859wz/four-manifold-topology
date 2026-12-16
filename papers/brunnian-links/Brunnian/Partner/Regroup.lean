module

public import Brunnian.Partner.Insert
public import Brunnian.Partner.Triple
public import Brunnian.Partner.Partner

/-!
# Regrouping P(A, B, A) inside a collar of the first copy of A

The overlapping groups are represented in the same handle coordinates.
Only the middle marking occurs in both. The second copy of A can have a
different marking, enabling us to use the two placements from Lemma 2.3.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- Classical inputs for the implication (ii) → (iii) of Theorem 2.1. -/
structure RegroupingInputs : Prop where
  partner : PartnerInputs
  extension : HandleExtension
  glue : SmoothGluing
  collars : CollarGermStraightening

namespace Partner

variable {A B H : Four} {μ ν ξ b s F : V → V}

/-- Data retained from the right-hand pair, now in handle coordinates. -/
structure RightSide (B : Four) (ν b s : V → V) : Prop where
  main : IsEmb b B.pts (int4 handle)
  shell : IsEmb s pairShell handle
  free : Disjoint (s '' pairShell) (b '' int4 B.pts)
  joinEq : ∀ x ∈ bd4 B.pts, b x = s (leftHole (ν x))

/-- Place the right-hand pair and return the prescribed smooth insertion. -/
theorem right_side (P : RegroupingInputs) (model : H.pts = handle)
    (d : PairDiagram B A ν ξ H) :
    ∃ b s F, RightSide B ν b s ∧
      IsEmb F ((handle \ groupR '' int4 handle) ∪ groupR '' pairShell) handle ∧
      EqOn F id (handle \ groupR '' int4 handle) ∧
      EqOn (F ∘ groupR) (groupR ∘ s) pairShell := by
  have std := P.partner.standard
  obtain ⟨p, hp, O, ho, hsub, eq⟩ := straighten_pair std P.extension P.collars model d
  have hs := hp.toIsEmb.comp d.shellEmb
  obtain ⟨F, hF, hout, hin⟩ := insert_shell std P.partner.openInteriors
    (groupR_emb std) hs ho hsub eq
  refine ⟨p ∘ d.first, p ∘ d.shell, F, ?_, hF, hout, hin⟩
  refine ⟨(hp.on_inside 4).toIsEmb.comp d.firstEmb, hs, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have h := hp.inj ((emb_region d.firstEmb).maps (inside_subset hy)) (d.shellEmb.maps hx) he
    exact disjoint_left.mp d.leftFree ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  · exact fun x hx => congrArg p (d.leftSeam x hx)

theorem right_in_collar (std : HandleFacts) {x : V} (hx : x ∈ handle) :
    groupR x ∈ handle \ slot1 '' int4 handle :=
  ⟨(emb_region (groupR_emb std)).maps hx, fun h =>
    disjoint_left.mp first_disjoint (image_mono inside_subset h) ⟨x, hx, rfl⟩⟩

theorem inside_collar (std : HandleFacts) (D : ProductCollar A slot1 μ) {x : V}
    (hx : x ∈ handle \ slot1 '' int4 handle) (hi : x ∈ int4 handle) :
    D.shell x ∈ int4 A.pts := by
  by_contra hn
  obtain ⟨y, hy, he⟩ := D.outer.ge (show D.shell x ∈ bd4 A.pts from ⟨D.emb.maps hx, hn⟩)
  exact (std.boundary.ge hy).2 (D.emb.inj (seam_outside std (slot1_emb std) hy) hx he ▸ hi)

variable (std : HandleFacts) (u : RightSide B ν b s)
    (hout : EqOn F id (handle \ groupR '' int4 handle))
    (hin : EqOn (F ∘ groupR) (groupR ∘ s) pairShell)

include std u hout hin in
theorem folded_location {x : V} (hx : x ∈ pairShell) :
    F (groupL x) ∈ handle \ slot1 '' int4 handle ∧ F (groupL x) ∈ int4 handle := by
  rcases groupL_domain std hx with h | ⟨y, hy, he⟩
  · rw [hout h, id_eq]
    exact ⟨⟨h.1, (groupL_shell std hx).1⟩, (groupL_emb std).maps hx.1⟩
  · have eq : F (groupL x) = groupR (s y) := (congrArg F he.symm).trans (hin hy)
    rw [eq]
    exact ⟨right_in_collar std (u.shell.maps hy), (groupR_emb std).maps (u.shell.maps hy)⟩

include std u hout hin in
theorem folded_free {x y : V} (hx : x ∈ pairShell) (hy : y ∈ int4 B.pts) :
    groupR (b y) ≠ F (groupL x) := by
  intro he
  rcases groupL_domain std hx with h | ⟨z, hz, hz'⟩
  · rw [hout h, id_eq] at he
    exact h.2 ⟨b y, u.main.maps (inside_subset hy), he⟩
  · have eq : groupR (b y) = groupR (s z) :=
      he.trans ((congrArg F hz'.symm).trans (hin hz))
    have h := (groupR_emb std).inj ((emb_region u.main).maps (inside_subset hy))
      (u.shell.maps hz) eq
    exact disjoint_left.mp u.free ⟨z, hz, rfl⟩ ⟨y, hy, h⟩

include std u hout hin in
/-- The left shell, the compressed copy of A and the middle copy of B
form a marked pair in the interior of A. -/
theorem regroup (D : ProductCollar A slot1 μ) (ma : Marking A μ) (mb : Marking B ν)
    (hF : IsEmb F ((handle \ groupR '' int4 handle) ∪ groupR '' pairShell) handle) :
    Placement A B A μ ν D.core.f (D.shell ∘ groupR ∘ b) (D.shell ∘ F ∘ groupL) := by
  have right (x : V) (hx : x ∈ B.pts) :
      groupR (b x) ∈ handle \ slot1 '' int4 handle :=
    right_in_collar std ((emb_region u.main).maps hx)
  have folded := fun {x : V} (hx : x ∈ pairShell) => folded_location std u hout hin hx
  refine ⟨D.core.emb.restrict Subset.rfl D.coreIn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := (groupR_emb std).comp (emb_region u.main)
    apply (D.emb.comp (he.restrict Subset.rfl (fun x hx => right x hx))).restrict Subset.rfl
    intro x hx
    exact inside_collar std D (right x hx) (he.maps hx)
  · have he := hF.comp ((groupL_emb std).restrict sdiff_subset (groupL_domain std))
    apply (D.emb.comp (he.restrict Subset.rfl (fun _ hx => (folded hx).1))).restrict Subset.rfl
    intro x hx
    exact inside_collar std D (folded hx).1 (folded hx).2
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hs := D.exterior.le ⟨_, right y hy, he⟩
    have hxb : x ∈ bd4 A.pts := ⟨hx, fun h => hs.2 ⟨x, h, rfl⟩⟩
    have hμ := seam_sub (ma.maps hxb)
    have eq : D.shell (groupR (b y)) = D.shell (slot1 (μ x)) := he.trans (D.joinEq x hxb)
    have hslot : slot1 (μ x) ∈ handle \ slot1 '' int4 handle := by
      refine ⟨(emb_region (slot1_emb std)).maps hμ, ?_⟩
      rintro ⟨z, hz, hz'⟩
      exact (std.boundary.ge (ma.maps hxb)).2
        ((slot1_emb std).inj (inside_subset hz) hμ hz' ▸ hz)
    have h := D.emb.inj (right y hy) hslot eq
    exact disjoint_left.mp first_disjoint ⟨μ x, hμ, rfl⟩
      ⟨b y, (emb_region u.main).maps hy, h⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (D.exterior.le ⟨_, (folded hx).1, rfl⟩).2
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact folded_free std u hout hin hx hy
      (D.emb.inj (right y (inside_subset hy)) (folded hx).1 he)
  · intro x hx
    have hμ := seam_sub (ma.maps hx)
    have hs : slot1 (μ x) ∈ handle \ groupR '' int4 handle :=
      ⟨(emb_region (slot1_emb std)).maps hμ, fun h =>
        disjoint_left.mp first_disjoint ⟨μ x, hμ, rfl⟩ (image_mono inside_subset h)⟩
    change D.core.f x = D.shell (F ((groupL ∘ leftHole) (μ x)))
    rw [first_ball, hout hs, id_eq, D.joinEq x hx]
  · intro x hx
    change D.shell (groupR (b x)) = D.shell (F ((groupL ∘ rightHole) (ν x)))
    rw [middle_left, ← middle_right, u.joinEq x hx]
    exact congrArg D.shell (hin (left_pair std (mb.maps hx))).symm

end Partner
end Brunnian

