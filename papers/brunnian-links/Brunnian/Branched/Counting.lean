module

public import Brunnian.Branched.Covers
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Counting sheets after a smooth extension

A smooth map of compact manifolds which is locally diffeomorphic off a
closed locus restricts to a covering off that locus. The degree need be
checked on only one fiber in each connected component. Both facts are
deduced here from Mathlib's theorems on local homeomorphisms.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology

namespace SmoothCoverOn

theorem fiber_card {E T : Type} [TopologicalSpace E] [TopologicalSpace T] {p : E → T}
    (h : IsCoveringMap p) : IsLocallyConstant (fun x => Nat.card ↥(p ⁻¹' {x})) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
  obtain ⟨inst,U,hx,hU,hpU,e,he⟩ := h x
  filter_upwards [hU.mem_nhds hx] with y hy
  have hy' : IsEvenlyCovered p y (p ⁻¹' {x}) := ⟨inst,U,hy,hU,hpU,e,he⟩
  exact Nat.card_congr hy'.fiberHomeomorph.symm.toEquiv

variable {X Y C D A B : Region} {f q : V → V} {d : ℕ}

def toFiber (hm : MapsTo q X Y) (y : Y) :
    FiberOn q X y.val ≃ ↥((hm.restrict q X Y) ⁻¹' {y}) where
  toFun x := ⟨x.val,Subtype.ext x.property⟩
  invFun x := ⟨x.val,congrArg Subtype.val (show hm.restrict q X Y x.val = y from x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem of_one_fiber (hm : MapsTo q X Y) (hl : LocalDiffOn q X Y)
    (hp : IsCoveringMap (hm.restrict q X Y)) (hy : IsPreconnected Y)
    (hd : 0 < d) {y : V} (hy₀ : y ∈ Y) (h₀ : Nat.card (FiberOn q X y) = d) :
    SmoothCoverOn d q X Y := by
  have count (z : V) (hz : z ∈ Y) : Nat.card (FiberOn q X z) = d := by
    let := isPreconnected_iff_preconnectedSpace.mp hy
    rw [Nat.card_congr (toFiber hm ⟨z,hz⟩),
      (fiber_card hp).apply_eq_of_isPreconnected isPreconnected_univ
        (mem_univ _) (mem_univ (⟨y,hy₀⟩ : Y)),
      ← Nat.card_congr (toFiber hm ⟨y,hy₀⟩)]
    exact h₀
  have pos (z : V) (hz : z ∈ Y) : Nonempty (FiberOn q X z) ∧ Finite (FiberOn q X z) :=
    Nat.card_pos_iff.mp ((count z hz).symm ▸ hd)
  refine ⟨hm,?_,hp,hl,fun z hz => ⟨(pos z hz).2,count z hz⟩⟩
  intro z hz
  obtain ⟨⟨x,hx⟩⟩ := (pos z hz).1
  exact ⟨x.val,x.property,hx⟩

theorem local_chart (hm : MapsTo q X Y)
    (hc : IsClosed C) (hd : IsClosed D)
    (he : ∀ x ∈ X, q x ∈ D ↔ x ∈ C)
    (hl : LocalDiffOn q (X \ C) (Y \ D)) :
    IsLocalHomeomorphOn (hm.restrict q X Y)
      ((hm.restrict q X Y) ⁻¹' (Subtype.val ⁻¹' (Y \ D))) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have hxD : q x.val ∉ D := (show q x.val ∈ Y \ D from hx).2
  have hxC := (he _ x.property).not.mp hxD
  obtain ⟨U,W,hU,hW,hxU,hq⟩ := hl x.val ⟨x.property,hxC⟩
  let u := Cᶜ ∩ U
  let w := Dᶜ ∩ W
  have hu : IsOpen u := hc.isOpen_compl.inter hU
  have hw : IsOpen w := hd.isOpen_compl.inter hW
  have hd' : IsDiff q (X ∩ u) (Y ∩ w) := by
    simpa only [u,w,sdiff_eq, inter_assoc] using hq
  let l := asSubtype (X := X) (A := X ∩ u) (U := u) inter_subset_left
    (fun _ hx => ⟨And.intro hx,And.right⟩)
  let r := asSubtype (X := Y) (A := Y ∩ w) (U := w) inter_subset_left
    (fun _ hy => ⟨And.intro hy,And.right⟩)
  refine ⟨(Subtype.val ⁻¹' u : Set X), (hu.preimage continuous_subtype_val).mem_nhds
    (show x.val ∈ u from ⟨hxC,hxU⟩),?_⟩
  exact (hw.preimage (continuous_subtype_val (p := (· ∈ Y)))).isOpenEmbedding_subtypeVal.comp
    ((l.symm.trans hd'.homeo).trans r).isOpenEmbedding

theorem compact_restriction (hx : IsCompact X) (hm : MapsTo q X Y) (hs : SmoothOn q X)
    (hc : IsClosed C) (hd : IsClosed D) (he : ∀ x ∈ X, q x ∈ D ↔ x ∈ C)
    (hl : LocalDiffOn q (X \ C) (Y \ D)) :
    IsCoveringMap (hl.maps.restrict q (X \ C) (Y \ D)) := by
  let := isCompact_iff_compactSpace.mp hx
  have hq : Continuous (hm.restrict q X Y) := hs.continuousOn.domRestrict.subtype_mk _
  have h := IsCoveringMapOn.of_isLocalHomeomorphOn hq (local_chart hm hc hd he hl)
  let l := asSubtype (A := X \ C) (U := q ⁻¹' (Y \ D)) sdiff_subset (fun x hx =>
    show q x ∈ Y \ D ↔ x ∈ X \ C from
      ⟨fun h => ⟨hx,(he _ hx).not.mp h.2⟩,fun h => ⟨hm hx,(he _ hx).not.mpr h.2⟩⟩)
  let r := asSubtype (A := Y \ D) (U := Y \ D) sdiff_subset (fun _ _ => Iff.rfl)
  exact (h.isCoveringMap_restrictPreimage.comp_homeomorph l).homeomorph_comp r.symm

/-- A known restriction supplies a fiber with the required cardinality. -/
theorem extend (h : SmoothCoverOn d f A B) (ha : A ⊆ X \ C) (hb : B ⊆ Y \ D)
    (ho : B.Nonempty) (hx : IsCompact X) (hy : IsPreconnected (Y \ D))
    (hm : MapsTo q X Y) (hs : SmoothOn q X) (hc : IsClosed C) (hd : IsClosed D)
    (he : ∀ x ∈ X, q x ∈ D ↔ x ∈ C) (hl : LocalDiffOn q (X \ C) (Y \ D))
    (heq : EqOn q f A) (hp : ∀ x ∈ X, q x ∈ B → x ∈ A) :
    SmoothCoverOn d q (X \ C) (Y \ D) := by
  obtain ⟨y,hy₀⟩ := ho
  obtain ⟨x,hx₀,hxy⟩ := h.onto hy₀
  have hd' : 0 < d := by
    rw [← (h.degree _ hy₀).2]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x,hx₀⟩,hxy⟩⟩,(h.degree _ hy₀).1⟩
  let e : FiberOn f A y ≃ FiberOn q (X \ C) y := {
    toFun := fun x => ⟨⟨x.val.val,ha x.val.property⟩,(heq x.val.property).trans x.property⟩
    invFun := fun x =>
      have hxA := hp x.val.val x.val.property.1 (x.property.symm ▸ hy₀)
      ⟨⟨x.val.val,hxA⟩,(heq hxA).symm.trans x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact of_one_fiber hl.maps hl (compact_restriction hx hm hs hc hd he hl)
    hy hd' (hb hy₀) ((Nat.card_congr e.symm).trans (h.degree _ hy₀).2)

end SmoothCoverOn
end Brunnian
