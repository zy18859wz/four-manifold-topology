module

public import Brunnian.Partner.Change

/-!
# The small tube in an outside collar

A collar of a marked boundary is written as a circle times the annulus
between two three-balls. The map on the remaining copy of the manifold is
a collar compression. It need not fix points outside the chosen compact set.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- A boundary collar with a specified parametrization on its inner face. -/
structure ProductCollar (A : Four) (hole μ : V → V) where
  core : Emb A A
  shell : V → V
  coreIn : MapsTo core.f A.pts (int4 A.pts)
  compression : core.emb.map.Homotopic (ContinuousMap.id _)
  emb : IsEmb shell (handle \ hole '' int4 handle) A.pts
  exterior : shell '' (handle \ hole '' int4 handle) = A.pts \ core.f '' int4 A.pts
  outer : shell '' seam = bd4 A.pts
  joinEq : ∀ x ∈ bd4 A.pts, core.f x = shell (hole (μ x))

/-- The smooth collar theorem and collar compression. For a translated
inner ball use concentric collar parameters followed by the usual isotopy
of one parametrized ball relative to the outer sphere. -/
def ProductCollarTheorem : Prop :=
  ∀ {A : Four} {μ : V → V}, A.Compact → Marking A μ →
    ∀ (c r : ℝ), 0 < r → |c| + r < 1 →
    ∀ C : Region, IsCompact C → C ⊆ int4 A.pts →
      ∃ D : ProductCollar A (fiberBall c r) μ, EqOn D.core.f id C

namespace ProductCollar

variable {A : Four} {f g μ : V → V}
    (D : ProductCollar A f μ) {R : Region} (ann : AnnulusFacts f g R)
    (eq : R = handle \ f '' int4 handle)

theorem core_iso : Bijective D.core.π := Partner.iso_of_homotopic_id D.core D.compression

include ann in
theorem outer_subset : seam ⊆ R := (subset_union_left.trans ann.boundary.ge).trans edge_subset

include eq in
theorem shell_emb : IsEmb D.shell R A.pts := eq.symm ▸ D.emb

include ann in
theorem shell_iso (ba : BoundaryIso A) {W : Four} (hw : W.pts = R)
    (j : Emb W A) (hj : j.f = D.shell) : Bijective j.π := by
  obtain ⟨S, i, hS, hd, hi, bi⟩ := ba
  obtain ⟨a, ha⟩ := hd
  obtain ⟨T, ht⟩ := Partner.model_image ha
  have sub : T.pts ⊆ W.pts := ht.le.trans ((outer_subset ann).trans hw.ge)
  let l := Emb.incl T W sub
  apply Partner.iso_after j l (ann.outer ht hw l rfl)
  apply Partner.iso_through_boundary (show BoundaryIso A from ⟨S, i, hS, ⟨a, ha⟩, hi, bi⟩)
  exact (j.comp l).emb.on_image Subset.rfl (by
    change (j.f ∘ id) '' T.pts = _
    rw [hj, comp_id, ht]
    exact D.outer)

include eq ann in
/-- An embedded model of the surviving slot, with its isomorphism on π₁. -/
theorem slot_iso {H : Four} (model : H.pts = handle) (ba : BoundaryIso A) :
    ∃ s : Emb H A, s.f = D.shell ∘ g ∧ Bijective s.π := by
  obtain ⟨W, hw⟩ := ann.model
  have hs : IsEmb D.shell W.pts A.pts := by rw [hw]; exact D.shell_emb eq
  let j := Emb.ofMap W A hs
  have hi : IsEmb g H.pts W.pts := by
    rw [model, hw]
    exact Partner.emb_region ann.main
  let i := Emb.ofMap H W hi
  exact ⟨j.comp i, rfl, Partner.iso_comp j i (D.shell_iso ann ba hw j rfl)
    (ann.iso model hw i rfl)⟩

include eq ann in
theorem slot_inside : MapsTo (D.shell ∘ g) handle (int4 A.pts) := by
  intro x hx
  have hg := ann.main.maps hx
  have hs := D.shell_emb eq
  have hin := hs.maps (inside_subset hg)
  by_contra hn
  have hb : D.shell (g x) ∈ bd4 A.pts := ⟨hin, hn⟩
  obtain ⟨y, hy, he⟩ := D.outer.ge hb
  have h := hs.inj (outer_subset ann hy) (inside_subset hg) he
  exact (ann.boundary.ge (Or.inl hy)).2 (h.symm ▸ hg)

include eq ann in
theorem slot_disjoint (hm : Marking A μ) :
    Disjoint ((D.shell ∘ g) '' handle) (D.core.f '' A.pts) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hg := ann.main.maps hx
  have hs := D.shell_emb eq
  have free : D.shell (g x) ∈ A.pts \ D.core.f '' int4 A.pts :=
    D.exterior.le ⟨g x, eq.le (inside_subset hg), rfl⟩
  have hyb : y ∈ bd4 A.pts := ⟨hy, fun h => free.2 ⟨y, h, he⟩⟩
  have hb : f (μ y) ∈ bd4 R := ann.boundary.ge (Or.inr ⟨μ y, hm.maps hyb, rfl⟩)
  have h := hs.inj (edge_subset hb) (inside_subset hg) ((D.joinEq y hyb).symm.trans he)
  exact hb.2 (h.symm ▸ hg)

include eq ann in
theorem slot_split (hm : Marking A μ) :
    D.shell '' (R \ g '' int4 handle) ∪ D.core.f '' A.pts =
      A.pts \ (D.shell ∘ g) '' int4 handle := by
  have h := (D.shell_emb eq).inj
  have hsub : g '' int4 handle ⊆ R :=
    (image_mono inside_subset).trans (Partner.emb_region ann.main).maps.image_subset
  have hd := D.slot_disjoint ann eq hm
  have hsh : D.shell '' R = A.pts \ D.core.f '' int4 A.pts := by rw [eq]; exact D.exterior
  rw [h.image_sdiff_subset hsub, hsh, image_image]
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1.1, hx.2⟩
    · exact ⟨D.core.emb.maps.image_subset hx,
        fun p => disjoint_left.mp hd (image_mono inside_subset p) hx⟩
  · rintro ⟨hx, hn⟩
    by_cases ha : x ∈ D.core.f '' A.pts
    · exact Or.inr ha
    · exact Or.inl ⟨⟨hx, fun h' => ha (image_mono inside_subset h')⟩, hn⟩

end ProductCollar
end Brunnian

