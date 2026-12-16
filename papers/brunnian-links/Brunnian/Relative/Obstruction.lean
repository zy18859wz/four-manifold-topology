module

public import Brunnian.Relative.Exterior
public import Brunnian.Satellite.Group

/-!
# Distinguishing the satellite disks from standard disks

An arbitrary diffeomorphism of pairs would identify their open complements,
even if the diffeomorphism permutes components and reverses orientations.
The standard complement embeds π₁-injectively in some J. For a nontrivial
word the essential companion embedding rules this out on the satellite side.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} {Δ L : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {Z : Four}

theorem open_of_pair (h : PairDiff (disk 4) L Δ) (sub : ∀ i, L i ⊆ disk 4) :
    Diffeomorphic (openDisks L) (openDisks Δ) := by
  obtain ⟨f,hf,he⟩ := h
  have hi : IsDiff f (int4 (disk 4)) (int4 (disk 4)) := hf.on_inside 4
  refine ⟨f,hi.toIsEmb.on_image sdiff_subset ?_⟩
  unfold openDisks
  rw [hi.inj.image_sdiff,hf.inj.image_inter inside_subset (iUnion_subset sub),hi.image,he]
  ext x
  simp only [mem_sdiff,mem_inter_iff]
  tauto

variable [Finite ι]

/-- This applies to the interior of an arbitrary standard disk exterior.
A collar push also gives the assertion for the compact exterior. -/
theorem standard_fits (P : AxisChoice) (c : StandardChart Δ)
    (hd : Diffeomorphic (int4 Z.pts) (openDisks Δ)) : FitsJ Z := by
  obtain ⟨U,hU⟩ := link_of_system P.recognition.link c.unlink.system
  have un : Spanned U.L (sphere 4) := by rw [hU]; exact c.unlink
  have f := (U.standard_fits P.recognition un).2.1
  obtain ⟨B,j,_,hb,_,bj⟩ := front_group P c.positive hU
  obtain ⟨I,_,r,hI,_,_,br⟩ := P.recognition.product.collar Z
  apply FitsJ.pullback _ r br.1
  apply FitsJ.of_compact P.recognition.product (f.pullback j bj.1)
  rw [hb,hI]
  exact (hd.trans ⟨_,c.original_complement⟩).symm

/-- The inclusion of the compact companion exterior carries the original
word across the two comparison isomorphisms. In particular the obstruction
works on any such intermediate manifold, irrespective of its boundary. -/
theorem excluded (P : AxisInputs) (E : EssentialInputs)
    (S : Satellite K w U D) (h : Hypothesis11 K) (hw : w ≠ 1)
    (j : Emb Z D.O) (hj : j.f = id) (bj : Bijective j.π)
    (hs : K.ext.pts ⊆ int4 Z.pts) : ¬ FitsJ Z := by
  obtain ⟨b,_,hi⟩ := S.companion_group P E.basis.surgery E.lift.cut h.2.1
  obtain ⟨k,hk,bk⟩ := D.in_open P.link P.shapes.capFace
  have r := (hi.map k hk).restrict j hj bj (hs.trans inside_subset)
  apply (r.carries hs).obstructs (h.obstruction E)
  intro eq
  apply hw
  apply b.injective
  apply bk.1
  apply (j.equiv bj).symm.injective
  simpa only [map_one] using eq

/-- Both the compact and open standard models are ruled out.
The comparison allows arbitrary choices of smooth roundings. -/
theorem nonstandard (P : AxisChoice) (c : StandardChart Δ)
    (no : ¬ FitsJ Z) (hd : Diffeomorphic (int4 Z.pts) (openDisks L)) :
    (¬ Diffeomorphic (openDisks L) (openDisks Δ)) ∧
    ∀ A : Four, Diffeomorphic (int4 A.pts) (openDisks Δ) →
      (¬ Diffeomorphic Z.pts A.pts) ∧ ¬ Diffeomorphic (int4 Z.pts) (int4 A.pts) := by
  refine ⟨fun e => no (standard_fits P c (hd.trans e)),fun A hA => ?_⟩
  exact ⟨fun e => no ((standard_fits P c hA).congr e),
    fun e => no (standard_fits P c (e.trans hA))⟩

end Brunnian.Relative
