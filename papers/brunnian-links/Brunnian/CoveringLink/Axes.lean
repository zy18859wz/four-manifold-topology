module

public import Brunnian.CoveringLink.Match
public import Brunnian.CoverGroups.Sheets

/-!
# Embedded lifts and their words

One lemma applies both to the solid axis tube in the pattern and to the
companion exterior in the satellite. The lift with basing from the jth
power of the chosen meridian has the precise marked word on that sheet.
This also identifies every component geometrically, before any filling.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

namespace BranchedLink
variable {m d : ℕ} [NeZero d] {p : Fin m → ℕ} {i : Fin m}
    {D : LinkData (Fin m)} {b : FreeGroup (Fin m) ≃* D.X.π}
    (B : BranchedLink D b i d)

theorem axis_family (hm : 2 ≤ m)
    {A : Four} (a : Emb A D.X) (e : Zed ≃* A.π)
    (he : a.π (e zGen) = b (axisWord p)) :
    ∃ l : ZMod d → Emb A B.F.X,
      Branched.Lifts d B.q A.pts B.F.X.pts a.f (fun j => (l j).f) ∧
      ∀ j, B.j.π ((l j).π (e zGen)) = B.l (CoverGroups.axisClass hm p i j) := by
  have ht (x : A.π) : character i d (b.symm (a.π x)) = 1 := by
    obtain ⟨n,rfl⟩ := cyclic_generated e x
    rw [map_zpow,he,map_zpow,b.symm_apply_apply,map_zpow,axisWord_map_comm hm,one_zpow]
  obtain ⟨l,hl,hπ⟩ := B.lift_family a ht
  refine ⟨l,hl,fun j => B.sheet _ _ (axisWord_map_comm hm _) j ?_⟩
  simpa only [sheetLoop,he,b.symm_apply_apply] using hπ j (e zGen)

theorem interior_lift {A : Four} {a : V → V} {l : ZMod d → V → V}
    (hl : Branched.Lifts d B.q A.pts B.F.X.pts a l)
    (ha : MapsTo a A.pts (int4 D.X.pts)) (j : ZMod d) :
    IsEmb (l j) A.pts (int4 B.F.X.pts) := by
  apply (hl.emb j).restrict Subset.rfl
  intro x hx
  apply (B.p.localDiff.inside_iff ((hl.emb j).maps hx)).mp
  rw [B.pMap]
  change (B.q ∘ l j) x ∈ _
  rw [hl.project j hx]
  exact ha hx

theorem companion_lifts (hm : 2 ≤ m)
    {A : Four} (ha : IncludedGenerator A D.X (b (axisWord p))) :
    ∃ (e : Zed ≃* A.π) (l : ZMod d → Emb A B.F.X),
      Branched.Lifts d B.q A.pts B.F.X.pts id (fun j => (l j).f) ∧
      ∀ j, (B.j.comp (l j)).π (e zGen) = B.l (CoverGroups.axisClass hm p i j) := by
  obtain ⟨a,e,ha,he⟩ := ha
  obtain ⟨l,hl,k⟩ := B.axis_family hm a e he
  rw [ha] at hl
  exact ⟨e,l,hl,k⟩

/-- The whole inverse image of the chosen part of the tube is accounted for
by the sheets in the exterior. This works also with the open tube. -/
theorem lifts_full {A R : Region} {a : V → V} {l : ZMod d → V → V}
    (hl : Branched.Lifts d B.q A B.F.X.pts a l) (ha : IsEmb a A D.X.pts)
    (hr : R ⊆ A) {x : V} (hx : x ∈ sphere 4) :
    B.q x ∈ a '' R ↔ ∃ j, x ∈ l j '' R := by
  constructor
  · intro h
    have he := (B.preimage x hx).mp (ha.maps.image_subset (image_mono hr h))
    exact (hl.parts ha.inj hr he).mp h
  · rintro ⟨j,y,hy,rfl⟩
    exact ⟨y,hy,(hl.project j (hr hy)).symm⟩

theorem tube_lifts (H : Branched.Inputs) (hm : 2 ≤ m)
    (dim : DimensionInputs) {t : V → V} (ht : IsEmb t handle (int4 D.X.pts))
    (hr : Represents D.X t (b (axisWord p))) :
    ∃ l : ZMod d → V → V, Branched.Lifts d B.q handle B.F.X.pts t l ∧
      Tubes handle B.Λ.X.pts l ∧
      ∀ j, Represents B.Λ.X (l j) (B.l (CoverGroups.axisClass hm p i j)) := by
  obtain ⟨A,a,e,hA,ha,he⟩ := hr.tubeWord H.standard (Partner.emb_region ht)
  obtain ⟨l,hl,hπ⟩ := B.axis_family hm a e he
  have mt : MapsTo a.f A.pts (int4 D.X.pts) := by rw [ha,hA]; exact ht.maps
  have h (j : ZMod d) := B.interior_lift hl mt j
  rw [ha,hA] at hl
  refine ⟨fun j => (l j).f,hl,⟨fun j => ?_,hl.disjoint⟩,fun j => ?_⟩
  · have h' := h j
    have mi := dim.interior B.j
    rw [B.inclusion] at mi
    rw [← hA]
    exact Partner.emb_target h' mi
  · exact TubeWord.represents ⟨A,B.j.comp (l j),e,hA,
      show B.j.f ∘ (l j).f = _ by rw [B.inclusion,id_comp],hπ j⟩ H.circle

theorem null_tubes (H : Branched.Inputs) (Q : AvoidanceInputs) (hm : 2 ≤ m)
    (hp : ∀ k, 0 < p k) (h : d ∣ p i)
    {t : V → V} (ht : IsEmb t handle (int4 D.X.pts))
    (hr : Represents D.X t (b (axisWord p))) (un : Spanned D.L (sphere 4)) :
    ∃ l : ZMod d → V → V, Branched.Lifts d B.q handle B.F.X.pts t l ∧
      Spanned B.Λ.L (drill handle (sphere 4) l) := by
  obtain ⟨l,hl,hu,hπ⟩ := B.tube_lifts H hm Q.dimension ht hr
  obtain ⟨a,ha,_⟩ := B.Λ.in_open Q.link Q.shapes.capFace
  have hu' := hu.post_embedding Q.dimension a
  rw [ha] at hu'
  refine ⟨l,hl,B.Λ.span_away Q (B.spanned H un) hu' ?_⟩
  intro j
  have hh := (hπ j).map a
  rwa [ha,id_comp,(axisClass_eq_one_iff hm hp B.model.order i j).mpr h,map_one,map_one] at hh

end BranchedLink
end Brunnian
