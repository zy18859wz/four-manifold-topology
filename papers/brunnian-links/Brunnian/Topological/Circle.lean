module

public import Brunnian.Links.Retraction
public import Brunnian.Units.Unknot

/-!
# The circle homotopy type of an exterior

The radial homotopy on the handle is explicit. From unknottedness of
the original sphere we obtain a homeomorphism of the open complements.
The two applications of collar equivalence then give homotopy equivalence
of the compact exterior with the circle. No restriction of a topological
unknotting homeomorphism to a particular compact exterior is used.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function ContinuousMap

/-- An actual equivalence with the coordinate circle. -/
def CircleType (X : Region) : Prop := Nonempty (X ≃ₕ ↥(sphere 1))

namespace Circle

theorem section_sub : sphere 1 ⊆ handle := by
  intro x hx
  refine ⟨fun j hj => hx.1 j (by omega),hx.2,?_⟩
  rw [squareSum25,hx.1 2 (by decide),hx.1 3 (by decide),hx.1 4 (by decide)]
  norm_num

theorem projection : MapsTo (fiberBall 0 0) handle (sphere 1) := by
  intro x hx
  refine ⟨?_,(fiberBall_maps (r := 0) (c := 0) le_rfl (by norm_num) hx).2.1⟩
  intro j hj
  simp [fiberBall, show ¬ j.val < 2 by omega]

theorem project_section {x : V} (hx : x ∈ sphere 1) : fiberBall 0 0 x = x := by
  funext j
  by_cases h : j.val < 2
  · simp [fiberBall,h]
  · simp [fiberBall,h,hx.1 j (by omega)]

theorem handle_type : CircleType handle := by
  let R : C(↥handle,↥(sphere 1)) :=
    ⟨projection.restrict _ _ _, (fiberBall_smooth 0 0).continuous.continuousOn.domRestrict.subtype_mk _⟩
  let I := (IsEmb.incl section_sub).map
  have h (t : unitInterval) (x : ↥handle) : fiberBall 0 t.val x.val ∈ handle :=
    fiberBall_maps t.property.1 (by simpa using t.property.2) x.property
  refine ⟨R,I,?_,?_⟩
  · refine ⟨⟨⟨fun p => ⟨_,h p.1 p.2⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      have hj : Continuous (fun a : unitInterval × ↥handle => a.2.val j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
      by_cases hz : j.val < 2
      · simpa only [fiberBall,hz,↓reduceIte] using hj
      · simp [fiberBall,hz]
        fun_prop
    · intro x
      rfl
    · intro x
      exact Subtype.ext (show fiberBall 0 1 x.val = x.val by rw [fiberBall_zero_one,id_eq])
  · have e : R.comp I = ContinuousMap.id _ := ContinuousMap.ext
      fun x => Subtype.ext (project_section x.property)
    rw [e]

theorem tubes {M : Four} (c : M.Closed) {u : V → V} (hu : IsEmb u cap M.pts) :
    Tubes cap M.pts (fun _ : Unit => u) := by
  refine ⟨fun _ => ?_,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  rw [show int4 M.pts = M.pts from Body.int_eq_of_closed c]
  exact hu

theorem compact_to_open {M : Four} (c : M.Closed)
    {u : V → V} (hu : IsEmb u cap M.pts) :
    ∃ e : ↥(M.pts \ u '' int4 cap) ≃ₕ ↥(M.pts \ u '' belt), ∀ x, (e x).val = x.val := by
  have p := Ends.retraction (tubes c hu) c.1
  rw [drill_single,Ends.complement,solids,iUnion_const] at p
  exact p

theorem standard_complement (face : bd4 cap = seam) :
    CircleType (sphere 4 \ belt) := by
  obtain ⟨S,hs,cs⟩ := sphere_body (n := 4) (by decide) (by decide)
  have h := compact_to_open cs (u := Round.k) (by rw [hs]; exact Round.k_emb)
  rw [hs,Round.k_belt] at h
  obtain ⟨e,_⟩ := h
  obtain ⟨g⟩ := handle_type
  exact ⟨e.symm.trans ((Round.handle_cut face).homeo.symm.toHomotopyEquiv.trans g)⟩

end Circle

/-- Smooth special case of Freedman–Quinn, Theorem 11.7A. The group
hypothesis concerns the literal open complement of the parametrized
embedded sphere. We use only the resulting equivalence of pairs. -/
def FQUnknot : Prop :=
  ∀ {O : Four} {e : V → V}, IsEmb e (sphere 2) (sphere 4) →
    O.pts = sphere 4 \ e '' sphere 2 → Nonempty (O.π ≃* Zed) →
    ∃ f, TopIso f (sphere 4) (sphere 4) ∧ f '' (e '' sphere 2) = belt

variable {M : Four}

theorem Tubed.open_equivalence (K : Tubed M) (face : bd4 cap = seam)
    (c : M.Closed) :
    ∃ O : Four, O.pts = K.complement ∧
      Nonempty (K.ext.pts ≃ₕ O.pts) ∧ Nonempty (K.ext.π ≃* O.π) := by
  obtain ⟨_,O,_,he,_⟩ := standard_link_cut c (Circle.tubes c K.emb)
  simp only [iUnion_const] at he
  have t := Circle.compact_to_open c K.emb
  rw [← K.extPts,← he] at t
  obtain ⟨e,h⟩ := t
  have sub : K.ext.pts ⊆ O.pts := fun x hx => by
    rw [he]
    refine ⟨K.exterior_subset hx,?_⟩
    rw [K.extPts] at hx
    exact fun ht => hx.2 (image_mono (Round.belt_inside face) ht)
  let i := Emb.incl K.ext O sub
  exact ⟨O,he,⟨e⟩,⟨i.equiv (Partner.iso_of_equivalence i e h)⟩⟩

theorem Tubed.circle_type (K : Tubed M) (face : bd4 cap = seam)
    (fq : FQUnknot) (h : M.pts = sphere 4) (cyc : Nonempty (K.ext.π ≃* Zed)) :
    CircleType K.ext.pts := by
  obtain ⟨S,hs,cs⟩ := sphere_body (n := 4) (by decide) (by decide)
  have c : M.Closed := by
    unfold Body.Closed Body.Compact
    rw [h,← hs]
    exact cs
  obtain ⟨O,ho,⟨d⟩,⟨i⟩⟩ := K.open_equivalence face c
  obtain ⟨z⟩ := cyc
  let e := K.tube ∘ Stereo.span
  have image : e '' sphere 2 = K.knot := by unfold e; rw [image_comp,Stereo.span_image]; rfl
  have emb : IsEmb e (sphere 2) (sphere 4) := by
    rw [← h]
    exact K.emb.comp (Partner.emb_target
      (Stereo.span_emb.on_image (sphere_disk_subset 2) Stereo.span_image).toIsEmb belt_subset_cap)
  rw [complement,h,← image] at ho
  obtain ⟨f,hf,matchSphere⟩ := fq emb ho ⟨i.symm.trans z⟩
  have t := hf.sdiff emb.maps.image_subset matchSphere
  rw [← ho] at t
  obtain ⟨q⟩ := t.homeomorphic
  obtain ⟨j⟩ := Circle.standard_complement face
  exact ⟨d.trans (q.toHomotopyEquiv.trans j)⟩

end Brunnian.KnotUnits
