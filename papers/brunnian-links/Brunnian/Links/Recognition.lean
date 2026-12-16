module

public import Brunnian.Links.Comparison

/-!
# Recognition by surgery

The standard unlink is made by surgery on a complete basis. The passage
to arbitrary disjoint spanning disks uses isotopy extension, tubular
uniqueness and the boundary extension theorem for a single handle.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits ContinuousMap

structure RecognitionInputs : Prop where
  basis : BasisInputs
  morse : MorseInputs
  link : LinkInputs
  std : HandleFacts
  shapes : LinkShapes
  uniq : TubeUniqueness
  extendHandle : HandleExtension
  paste : RelativePaste
  product : ProductInputs

theorem BasisInputs.belt_model (P : BasisInputs) : Diffeomorphic (sphere 2) belt := by
  obtain ⟨R⟩ := P.gluing.round
  obtain ⟨r,hr,he⟩ := R.spans
  exact Diffeomorphic.trans ⟨r,hr.on_image (sphere_disk_subset 2) he⟩
    (Diffeomorphic.symm ⟨R.c,R.emb.onto_image.restrict_image belt_subset_cap⟩)

theorem FitsJ.of_isJ {m : ℕ} {Y : Four} (h : IsJ m Y) : FitsJ Y :=
  ⟨m,Y,h,Emb.id Y,fun _ _ e => e⟩

theorem FitsJ.of_compact {X O : Four} (P : ProductInputs)
    (h : FitsJ X) (hd : Diffeomorphic (int4 X.pts) O.pts) : FitsJ O := by
  obtain ⟨I,e,_,hI,_,he,_⟩ := P.collar X
  exact (h.pullback e he.1).congr (by rw [hI]; exact hd.symm)

def HomotopyFourSphere (N : Four) : Prop :=
  N.Closed ∧ Nonempty (N.pts ≃ₕ ↥(sphere 4))

open CategoryTheory in
theorem HomotopyFourSphere.trivial {N : Four} (h : HomotopyFourSphere N) (P : LinkInputs) :
    Subsingleton N.π := by
  obtain ⟨S,hS,_,hs⟩ := P.round
  have he := h.2
  rw [← hS] at he
  obtain ⟨e⟩ := he
  let a := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let u : a.functor.obj N.obj ≅ S.obj :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath (e N.base) S.base⟧
  let j : N.π ≃* FundamentalGroup S.pts (e N.base) := a.fullyFaithfulFunctor.mulEquivEnd N.obj
  let k : FundamentalGroup S.pts (e N.base) ≃* S.π := u.conj
  let q : N.π ≃* S.π := j.trans k
  exact ⟨fun x y => q.injective (hs.elim (q x) (q y))⟩

variable {ι : Type} [Finite ι]

namespace LinkData
variable (D : LinkData ι)

theorem standard (P : RecognitionInputs) (h : Spanned D.L (sphere 4)) :
    IsJ (Nat.card ι) D.Y ∧ D.HasBasis := by
  let _ := Fintype.ofFinite ι
  obtain ⟨U,hU,hJ,hb⟩ := standard_link P.basis P.morse P.link P.std ι
  rw [← Nat.card_eq_fintype_card] at hJ
  obtain ⟨H,hH⟩ := hU.isotopic h P.shapes.move P.shapes.diskFace
  obtain ⟨f,_,hf,e,_⟩ := compare_tubes (D := U) (C := D) P.link P.uniq P.shapes
    (H.diff (empty_subset _)) hH
  have d := e.surgery_diff P.basis.surgery P.std P.extendHandle P.paste hf
  exact ⟨⟨D.closed,hJ.2.post d⟩,e.transport hf hb⟩

theorem standard_fits (P : RecognitionInputs) (h : Spanned D.L (sphere 4)) :
    FitsJ D.X ∧ FitsJ D.O ∧ FitsJ D.Y := by
  have hy := FitsJ.of_isJ (D.standard P h).1
  obtain ⟨i,hi,_⟩ := D.in_surgery P.basis.surgery P.std
  have hx := hy.pullback i hi.1
  exact ⟨hx,FitsJ.of_compact P.product hx (D.collar P.link).1,hy⟩

theorem recognition (P : RecognitionInputs) (hb : D.HasBasis) :
    Spanned D.L (sphere 4) ↔ IsJ (Nat.card ι) D.Y := by
  refine ⟨fun h => (D.standard P h).1,fun h => ?_⟩
  obtain ⟨b,hb'⟩ := D.cores_of_basis P.basis.surgery P.std P.shapes hb
  exact basis_surgery_all_j P.basis h b hb' D.surgery

/-- Stronger form of the second assertion, with any closed simply
connected summand and an arbitrary initial number of handles. -/
theorem recognition_summand (P : BasisInputs) (std : HandleFacts) (s : LinkShapes)
    (hb : D.HasBasis) {N : Four} {r : ℕ} (c : N.Closed) (sc : Subsingleton N.π)
    (h : WithHandles r N.pts D.Y.pts) :
    Diffeomorphic N.pts (sphere 4) ∧ Spanned D.L (sphere 4) := by
  obtain ⟨b,hb'⟩ := D.cores_of_basis P.surgery std s hb
  obtain ⟨R⟩ := P.gluing.round
  have op := D.surgery
  rw [← R.pts] at op
  have a := basis_surgery_all P c sc D.closed h b hb' op
  rw [R.pts] at a
  exact a

end LinkData

/-- Proposition 3.1. The unlink can be any specified system with disjoint
spanning balls. There is no framing, labelling or orientation condition
on the diffeomorphism type of the surgery manifold. -/
theorem proposition_3_1 (P : RecognitionInputs) (D : LinkData ι) (hb : D.HasBasis)
    {U : ι → Region} (hu : Spanned U (sphere 4)) :
    (Isotopic true (sphere 4) ∅ D.L U ↔ IsJ (Nat.card ι) D.Y) ∧
    (∀ N : Four, HomotopyFourSphere N → WithHandles (Nat.card ι) N.pts D.Y.pts →
      Diffeomorphic N.pts (sphere 4) ∧ Isotopic true (sphere 4) ∅ D.L U) := by
  have un (h : Spanned D.L (sphere 4)) := h.isotopic hu P.shapes.move P.shapes.diskFace
  refine ⟨⟨fun h => (D.recognition P hb).mp ?_,fun h => un ((D.recognition P hb).mpr h)⟩,?_⟩
  · exact hu.via_isotopy (h.symm (empty_subset _) D.subset)
  · intro N hn h
    obtain ⟨e,k⟩ := D.recognition_summand P.basis P.std P.shapes hb hn.1 (hn.trivial P.link) h
    exact ⟨e,un k⟩

end Brunnian
