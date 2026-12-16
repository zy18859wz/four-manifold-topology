module

public import Brunnian.Partner.HalfInverse
public import Brunnian.Partner.Retraction
public import Brunnian.Branched.Straighten

/-!
# Continuing a local diffeomorphism across a compact subset of a face

Ambient extension and retraction provide one map along the compact set.
The derivatives are invertible there because the restriction to the first
side already has local smooth inverses. No global injectivity is required.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Filter Topology Branched
open scoped ContDiff

namespace Partner

variable {n : ℕ} {X Y A C : Region} {f : V → V}

/-- Continue the prescribed germs across the boundary of A. -/
theorem continue_germs (m : ManifoldDim n A) (sub : A ⊆ X)
    (c : IsCompact C) (ca : C ⊆ A) (cx : C ⊆ inside n X)
    (cy : MapsTo f C (inside n Y))
    (h : ∀ x ∈ C, ∃ U : Region, IsOpen U ∧ x ∈ U ∧ IsEmb f (A ∩ U) Y) :
    ∃ F : V → V, ∀ x ∈ C, NearDiff F X Y x ∧ F =ᶠ[𝓝[A] x] f := by
  have loc (x) (hx : x ∈ C) : ∃ U : Region, IsOpen U ∧ x ∈ U ∧
      ∃ p : V → V, ContDiffOn ℝ ∞ p U ∧ EqOn p f (A ∩ U) := by
    obtain ⟨U,hu,hxU,e⟩ := h x hx
    obtain ⟨W,hw,hxW,p,hp,ep⟩ := e.smooth x ⟨ca hx,hxU⟩
    exact ⟨_,hu.inter hw,⟨hxU,hxW⟩,p,hp.mono inter_subset_right,
      fun _ hy => (ep ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩).symm⟩
  obtain ⟨g,hg,eg⟩ := ambient_extension c loc
  have e : EqOn g f C := fun x hx => mem_of_mem_nhdsWithin (ca hx) (eg x hx)
  obtain ⟨r,hr,fix,p⟩ := compact_retract (c.image hg.continuous)
    (show g '' C ⊆ inside n Y by rw [image_congr e]; exact cy.image_subset)
  refine ⟨r ∘ g,fun x hx => ?_⟩
  obtain ⟨U,hu,hxU,em⟩ := h x hx
  have eq : r ∘ g =ᶠ[𝓝[A] x] f := by
    filter_upwards [self_mem_nhdsWithin,eg x hx,
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU)] with y hy ey hyU
    exact (congrArg r ey).trans (fix (em.maps ⟨hy,hyU⟩))
  obtain ⟨O,ho,hxO,he⟩ := open_near eq
  have s : A ∩ (U ∩ O) ⊆ A ∩ U := fun _ q => ⟨q.1,q.2.1⟩
  have a : IsEmb (r ∘ g) (A ∩ (U ∩ O)) Y :=
    (em.restrict s (em.maps.mono_left s)).congr (fun _ q => he _ ⟨q.1,q.2.2⟩)
  have ma := (m.2.2 _ (ca hx)).localize (Y := A ∩ (U ∩ O))
    (hu.inter ho) ⟨hxU,hxO⟩ (by rw [inter_assoc A (U ∩ O),inter_self])
  have hy : (r ∘ g) x ∈ inside n Y := by rw [he x ⟨ca hx,hxO⟩]; exact cy hx
  exact ⟨near_continuation m.1 (s.trans (inter_subset_left.trans sub)) ⟨ca hx,hxU,hxO⟩ ma
    (cx hx) hy a (hr.comp hg) (hg.continuous.continuousAt
      (p _ (mem_image_of_mem g hx))),eq⟩

end Partner

theorem standard_across : AcrossBoundary := by
  intro n X Y cX cY A B C ax by' m _ c ca f h
  refine Partner.continue_germs m ax c ca (ca.trans (ax.trans (Body.int_eq_of_closed cX).ge))
    (fun _ hx => (Body.int_eq_of_closed cY).ge (by' (h _ hx).mem.2)) ?_
  intro x hx
  obtain ⟨U,W,hu,_,u,d⟩ := h x hx
  exact ⟨U,hu,u.2,d.toIsEmb.restrict Subset.rfl (fun _ a => by' (d.maps a).1)⟩

end Brunnian
