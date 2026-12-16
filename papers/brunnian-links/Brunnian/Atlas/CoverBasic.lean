module

public import Brunnian.Atlas.CoverLocal
public import Brunnian.Atlas.Compact
public import Brunnian.Atlas.Loops
public import Brunnian.Finite.Base

/-!
# Smooth covers on spaces with atlases

A covering has a specified projection. Its fundamental group homomorphism
is evaluated at a point upstairs. The fiber count agrees with the index
of this image for a connected source, including infinite index.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function TopologicalSpace

namespace Matched
variable {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
    {a : G →* H} {b : K →* L}

/-- A commuting square of group isomorphisms carries the whole subgroup. -/
theorem map_range (u : G ≃* K) (v : H ≃* L) (e : ∀ x, v (a x) = b (u x)) :
    a.range.map v.toMonoidHom = b.range := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨u x,(e x).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := u.surjective z
    exact ⟨a x,⟨x,rfl⟩,e x⟩

theorem index (h : Matched a b) : a.range.index = b.range.index := by
  obtain ⟨u,v,e⟩ := h
  rw [← map_range u v e]
  exact (Subgroup.index_map_equiv _ v).symm

theorem finiteIndex (h : Matched a b) : a.range.FiniteIndex ↔ b.range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff,Subgroup.finiteIndex_iff,h.index]

end Matched

namespace Atlas

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F}

/-- A surjective smooth covering, allowing disconnected and infinite fibers. -/
structure Covering (A : Atlas n E) (B : Atlas m F) where
  f : C(E,F)
  onto : Surjective f
  cover : IsCoveringMap f
  localDiff : A.LocalDiff B f

namespace Covering
variable (p : A.Covering B) {d : ℕ}

abbrev Fiber (y : F) := ↥(p.f ⁻¹' {y})

def Degree (d : ℕ) : Prop := ∀ y, Finite (p.Fiber y) ∧ Nat.card (p.Fiber y) = d

def FinitelySheeted : Prop := ∃ d, p.Degree d

abbrev π (x : E) := FundamentalGroup.map p.f x

abbrev πAt {x : E} {y : F} (h : p.f x = y) := FundamentalGroup.mapOfEq p.f h

theorem injective (x : E) : Injective (p.π x) :=
  Branched.pointed_injective p.f p.cover x

theorem injectiveAt {x : E} {y : F} (h : p.f x = y) : Injective (p.πAt h) := by
  subst y
  rw [πAt,Branched.map_of_rfl]
  exact p.injective x

theorem degree_pos [Nonempty F] (hd : p.Degree d) : 0 < d := by
  obtain ⟨y⟩ := ‹Nonempty F›
  obtain ⟨x,hx⟩ := p.onto y
  rw [← (hd y).2]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩,(hd y).1⟩

theorem proper (hp : p.FinitelySheeted) : IsProperMap p.f := by
  obtain ⟨_,hd⟩ := hp
  exact proper_finite_cover p.cover (fun y => (hd y).1)

theorem compact [CompactSpace F] (hp : p.FinitelySheeted) : CompactSpace E := by
  have h := (p.proper hp).isCompact_preimage (isCompact_univ (X := F))
  rw [preimage_univ] at h
  exact isCompact_univ_iff.mp h

theorem countable [SecondCountableTopology F] (hp : p.FinitelySheeted) :
    SecondCountableTopology E := by
  obtain ⟨_,hd⟩ := hp
  exact second_countable p.cover (fun y => (hd y).1)

theorem diff_of_one (hp : p.Degree 1) : A.Diffeomorphism B p.f univ univ := by
  have hinj : Injective p.f := by
    intro x y h
    obtain ⟨u,hu⟩ := Nat.card_eq_one_iff_exists.mp (hp (p.f y)).2
    exact congrArg Subtype.val ((hu ⟨x,h⟩).trans (hu ⟨y,rfl⟩).symm)
  let e := Equiv.ofBijective p.f ⟨hinj,p.onto⟩
  have he : LeftInverse e.symm p.f := e.symm_apply_apply
  have hr : RightInverse e.symm p.f := e.apply_symm_apply
  have hc : Continuous e.symm := by
    rw [(p.cover.isQuotientMap p.onto).continuous_iff]
    exact continuous_id.congr (fun x => (he x).symm)
  refine ⟨⟨mapsTo_univ _ _,p.localDiff.smooth,e.symm,fun x _ => he x,?_⟩,
    surjOn_univ.mpr p.onto⟩
  exact p.localDiff.smooth_lift hc.continuousOn
    ((B.smooth_id _).congr (fun y _ => hr y))

section Connected
variable [ConnectedSpace E]

/-- A single fiber suffices for the index formula at any basepoint. -/
theorem index (x : E) (y : F) : (p.π x).range.index = Nat.card (p.Fiber y) := by
  let _ := A.path
  obtain ⟨z,rfl⟩ := p.onto y
  exact (Matched.base p.f x z).index.trans (Branched.pointed_index p.f p.cover z)

theorem degree_iff (x : E) : p.Degree d ↔ 0 < d ∧ (p.π x).range.index = d := by
  let _ : Nonempty F := ⟨p.f x⟩
  constructor
  · intro hd
    exact ⟨p.degree_pos hd,(p.index x (p.f x)).trans (hd _).2⟩
  · rintro ⟨hd,he⟩ y
    have eq := (p.index x y).symm.trans he
    exact ⟨(Nat.card_pos_iff.mp (eq.symm ▸ hd)).2,eq⟩

theorem finite_iff (x : E) : p.FinitelySheeted ↔ (p.π x).range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨h,e⟩ := (p.degree_iff x).mp hd
    exact e.symm ▸ h.ne'
  · intro h
    exact ⟨_,(p.degree_iff x).mpr ⟨Nat.pos_of_ne_zero h,rfl⟩⟩

theorem degree_iff_at {x : E} {y : F} (h : p.f x = y) :
    p.Degree d ↔ 0 < d ∧ (p.πAt h).range.index = d := by
  subst y
  rw [πAt,Branched.map_of_rfl]
  exact p.degree_iff x

theorem diff_of_surjective (x : E) (h : Surjective (p.π x)) :
    A.Diffeomorphism B p.f univ univ :=
  p.diff_of_one ((p.degree_iff x).mpr
    ⟨one_pos,Subgroup.index_eq_one.mpr (MonoidHom.range_eq_top.mpr h)⟩)

end Connected
end Covering
end Atlas
end Brunnian.Classifying
