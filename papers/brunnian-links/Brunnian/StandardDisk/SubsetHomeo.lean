module

public import Brunnian.StandardDisk.Subsets

/-!
# Recovering maps as homeomorphisms of the actual subsets

Both continuous and smooth comparisons preserve the pointwise formula
in the Euclidean coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open Appendix (E)
open StandardSphere (pad trim pad_embedding trim_pad)
open scoped ContDiff

variable {n m : ℕ} {X : Set (E n)} {Y : Set (E m)} {a : V → V} {f : E n → E m}

theorem Represents.continuous (h : Represents a f X) (hm : m ≤ 10)
    (c : ContinuousOn a (pad n '' X)) : ContinuousOn f X := by
  have t := c.comp (pad n).continuous.continuousOn (mapsTo_image _ _)
  apply ((trim hm).continuous.comp_continuousOn t).congr
  intro x hx
  rw [comp_apply,comp_apply,h _ hx,trim_pad]

theorem Represents.homeo (h : Represents a f X) (hn : n ≤ 10) (hm : m ≤ 10)
    (ha : TopIso a (pad n '' X) (pad m '' Y)) :
    ∃ e : X ≃ₜ Y, ∀ x : X, f x.val = (e x).val := by
  obtain ⟨b,hb,left,right⟩ := ha.inverse_exists
  have k := Represents.recover hn hb.maps
  have mf := (h.maps_iff hm).mp ha.maps
  have mg := (k.maps_iff hn).mp hb.maps
  have l := (h.left_iff hn (k.mono mf.image_subset)).mp left
  have r := (k.left_iff hm (h.mono mg.image_subset)).mp right
  exact ⟨⟨⟨mf.restrict _ _ _,mg.restrict _ _ _,
    fun x => Subtype.ext (l x.property),fun y => Subtype.ext (r y.property)⟩,
    (h.continuous hm ha.continuous).domRestrict.subtype_mk _,
    (k.continuous hn hb.continuous).domRestrict.subtype_mk _⟩,fun _ => rfl⟩

theorem Represents.smoothHomeo (h : Represents a f X) (hn : n ≤ 10) (hm : m ≤ 10)
    (ha : IsDiff a (pad n '' X) (pad m '' Y)) :
    ∃ e : X ≃ₜ Y, (∀ x : X, f x.val = (e x).val) ∧
      LocallySmooth (Subtype.val ∘ e) ∧ LocallySmooth (Subtype.val ∘ e.symm) := by
  obtain ⟨e,eq⟩ := h.homeo hn hm ha.top
  have d := (h.diff_iff hn hm).mp ha
  obtain ⟨g,hl,hg⟩ := d.inverse
  rw [d.image] at hg
  have inv (y : Y) : g y.val = (e.symm y).val := by
    have t := eq (e.symm y)
    rw [e.apply_symm_apply] at t
    rw [← t,hl (e.symm y).property]
  exact ⟨e,eq,(local_iff eq).mpr d.smooth,(local_iff inv).mpr hg⟩

theorem DiffeomorphismOn.smoothHomeo (h : DiffeomorphismOn f X Y)
    (hn : n ≤ 10) (hm : m ≤ 10) :
    ∃ e : X ≃ₜ Y, (∀ x : X, f x.val = (e x).val) ∧
      LocallySmooth (Subtype.val ∘ e) ∧ LocallySmooth (Subtype.val ∘ e.symm) :=
  (Represents.canonical hn f X).smoothHomeo hn hm
    (((Represents.canonical hn f X).diff_iff hn hm).mpr h)

end Brunnian.StandardDisk
