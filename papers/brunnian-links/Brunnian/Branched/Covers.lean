module

public import Brunnian.Branched.Definition

/-!
# Operations on smooth covering maps

Restriction to the whole inverse image preserves the sheet count.
Conjugating the two charts preserves the covering condition and the
smooth local inverses. Uniqueness of lifts is Mathlib's covering theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {X Y Z A B U : Region} {f g : V → V} {d : ℕ}

theorem IsDiff.pre_open (h : IsDiff f X Y) (hu : IsOpen U) :
    ∃ O : Region, IsOpen O ∧ X ∩ O = X ∩ f ⁻¹' U ∧ IsDiff f (X ∩ O) (Y ∩ U) := by
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp h.smooth.continuousOn U hu
  have heq : X ∩ O = X ∩ f ⁻¹' U := by rw [inter_comm,← he,inter_comm]
  refine ⟨O,hO,heq,h.toIsEmb.on_image inter_subset_left ?_⟩
  rw [heq,image_inter_preimage,h.image]

theorem IsDiff.post_open (h : IsDiff f X Y) (hu : IsOpen U) :
    ∃ O : Region, IsOpen O ∧ IsDiff f (X ∩ U) (Y ∩ O) := by
  obtain ⟨k,hk,hkf,hfk⟩ := h.inverse_exists
  obtain ⟨O,hO,_,he⟩ := hk.pre_open hu
  refine ⟨O,hO,h.toIsEmb.on_image inter_subset_left ?_⟩
  rw [← he.image,image_image]
  exact (image_congr (show EqOn (fun x => f (k x)) _root_.id (Y ∩ O)
    from fun _ hx => hfk hx.1)).trans (image_id _)

namespace LocalDiffOn

theorem smooth (h : LocalDiffOn f X Y) : SmoothOn f X := by
  apply SmoothOn.of_local
  intro x hx
  obtain ⟨U,W,hU,_,hxU,he⟩ := h x hx
  exact ⟨U,hU,hxU,he.smooth⟩

theorem maps (h : LocalDiffOn f X Y) : MapsTo f X Y := by
  intro x hx
  obtain ⟨U,W,_,_,hxU,he⟩ := h x hx
  exact (he.maps ⟨hx,hxU⟩).1

theorem of_diff (h : IsDiff f X Y) : LocalDiffOn f X Y :=
  fun _ _ => ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,by simpa using h⟩

theorem comp (hg : LocalDiffOn g Y Z) (hf : LocalDiffOn f X Y) : LocalDiffOn (g ∘ f) X Z := by
  intro x hx
  obtain ⟨U,W,hU,hW,hxU,he⟩ := hf x hx
  obtain ⟨R,S,hR,hS,hxR,hg'⟩ := hg _ (hf.maps hx)
  obtain ⟨A,hA,ha,hf'⟩ := he.pre_open hR
  obtain ⟨B,hB,hg''⟩ := hg'.post_open hW
  have hxA : x ∈ (X ∩ U) ∩ A := ha.symm ▸ show x ∈ (X ∩ U) ∩ f ⁻¹' R from ⟨⟨hx,hxU⟩,hxR⟩
  rw [inter_right_comm] at hg''
  refine ⟨U ∩ A,S ∩ B,hU.inter hA,hS.inter hB,⟨hxU,hxA.2⟩,?_⟩
  rw [← inter_assoc,← inter_assoc]
  exact hg''.comp hf'

theorem pullback (h : LocalDiffOn f X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    (he : ∀ x ∈ X, f x ∈ B ↔ x ∈ A) : LocalDiffOn f A B := by
  intro x hx
  obtain ⟨U,W,hU,hW,hxU,hd⟩ := h x (ha hx)
  refine ⟨U,W,hU,hW,hxU,hd.toIsEmb.on_image (fun _ hz => ⟨ha hz.1,hz.2⟩) ?_⟩
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(he z (ha hz.1)).mpr hz.1,(hd.maps ⟨ha hz.1,hz.2⟩).2⟩
    · rintro ⟨hy,hy'⟩
      obtain ⟨z,hz,rfl⟩ := hd.onto ⟨hb hy,hy'⟩
      exact ⟨z,⟨(he z hz.1).mp hy,hz.2⟩,rfl⟩

end LocalDiffOn

/-- An intrinsic fiber, with the ambient subset made explicit. -/
abbrev FiberOn (f : V → V) (X : Region) (y : V) := {x : X // f x.val = y}

namespace SmoothCoverOn

theorem count_of_equiv {α β : Type} (e : α ≃ β)
    (h : Finite β ∧ Nat.card β = d) : Finite α ∧ Nat.card α = d := by
  let := h.1
  exact ⟨Finite.of_equiv β e.symm,(Nat.card_congr e).trans h.2⟩

theorem pre (h : SmoothCoverOn d f X Y) (hg : IsDiff g A X) :
    SmoothCoverOn d (f ∘ g) A Y := by
  refine ⟨h.maps.comp hg.maps,h.onto.comp hg.onto,
    h.cover.comp_homeomorph hg.homeo,h.localDiff.comp (.of_diff hg),?_⟩
  intro y hy
  obtain ⟨k,hk,hkg,hgk⟩ := hg.inverse_exists
  let e : FiberOn (f ∘ g) A y ≃ FiberOn f X y := {
    toFun := fun x => ⟨⟨g x.val.val,hg.maps x.val.property⟩,x.property⟩
    invFun := fun x => ⟨⟨k x.val.val,hk.maps x.val.property⟩,
      (congrArg f (hgk x.val.property)).trans x.property⟩
    left_inv := fun x => Subtype.ext (Subtype.ext (hkg x.val.property))
    right_inv := fun x => Subtype.ext (Subtype.ext (hgk x.val.property)) }
  exact count_of_equiv e (h.degree y hy)

theorem post (h : SmoothCoverOn d f X Y) (hg : IsDiff g Y B) :
    SmoothCoverOn d (g ∘ f) X B := by
  refine ⟨hg.maps.comp h.maps,hg.onto.comp h.onto,
    h.cover.homeomorph_comp hg.homeo,(LocalDiffOn.of_diff hg).comp h.localDiff,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hg.onto hy
  let e : FiberOn (g ∘ f) X (g z) ≃ FiberOn f X z := {
    toFun := fun x => ⟨x.val,hg.inj (h.maps x.val.property) hz x.property⟩
    invFun := fun x => ⟨x.val,congrArg g x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact count_of_equiv e (h.degree z hz)

def asSubtype (ha : A ⊆ X) (he : ∀ x ∈ X, x ∈ U ↔ x ∈ A) :
    A ≃ₜ ↥(Subtype.val ⁻¹' U : Set X) where
  toFun x := ⟨⟨x.val,ha x.property⟩,(he _ (ha x.property)).mpr x.property⟩
  invFun x := ⟨x.val.val,(he _ x.val.property).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem pullback (h : SmoothCoverOn d f X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    (he : ∀ x ∈ X, f x ∈ B ↔ x ∈ A) : SmoothCoverOn d f A B := by
  refine ⟨fun x hx => (he x (ha hx)).mpr hx, ?_, ?_, h.localDiff.pullback ha hb he, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.onto (hb hy)
    exact ⟨x,(he x hx).mp hy,rfl⟩
  · let l := asSubtype (U := f ⁻¹' B) ha he
    let r := asSubtype (U := B) hb (fun _ _ => Iff.rfl)
    exact ((h.cover.restrictPreimage (Subtype.val ⁻¹' B)).comp_homeomorph l).homeomorph_comp r.symm
  · intro y hy
    let e : FiberOn f A y ≃ FiberOn f X y := {
      toFun := fun x => ⟨⟨x.val.val,ha x.val.property⟩,x.property⟩
      invFun := fun x => ⟨⟨x.val.val,(he _ x.val.property).mp (x.property.symm ▸ hy)⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact count_of_equiv e (h.degree y (hb hy))

theorem unique (h : SmoothCoverOn d f X Y) (hc : IsPreconnected A) {u v : V → V}
    (hu : MapsTo u A X) (hv : MapsTo v A X) (cu : ContinuousOn u A) (cv : ContinuousOn v A)
    (he : EqOn (f ∘ u) (f ∘ v) A) {x : V} (hx : x ∈ A) (e : u x = v x) : EqOn u v A := by
  let := isPreconnected_iff_preconnectedSpace.mp hc
  have hu' : Continuous (hu.restrict u A X) := cu.domRestrict.subtype_mk _
  have hv' : Continuous (hv.restrict v A X) := cv.domRestrict.subtype_mk _
  have hh := h.cover.eq_of_comp_eq hu' hv' (funext fun a => Subtype.ext (he a.property))
    ⟨x,hx⟩ (Subtype.ext e)
  exact fun z hz => congrArg Subtype.val (congrFun hh ⟨z,hz⟩)

theorem pointed {L M : Four} (h : SmoothCoverOn d f L.pts M.pts) :
    ∃ p : Cover L M, p.f = f ∧ p.Degree d := by
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous L M h.localDiff.smooth.continuousOn h.maps
  exact ⟨⟨f,φ,hφ,h.maps,h.onto,h.cover,h.localDiff⟩,rfl,fun y => h.degree _ y.property⟩

theorem of_cover {L M : Four} (p : Cover L M) (hp : p.Degree d) :
    SmoothCoverOn d p.f L.pts M.pts :=
  ⟨p.maps,p.onto,p.cover,p.localDiff,fun y hy => hp ⟨y,hy⟩⟩

end SmoothCoverOn
end Brunnian
