module

public import Brunnian.TheoremB
public import Brunnian.Relative.Main

/-!
# Cyclic surgery on the disk exterior

The meridians on the disk side are measured by the actual inclusion in
the complement of the capped link, which is an isomorphism on π₁. Both
the compact manifold and its interior carry the same labeled invariant.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative
open Function Set KnotUnits

variable {m : ℕ} {p q : Fin m → ℕ} {M : Four} {K : Tubed M} {Z I : Four}
    {U D : LinkData (Fin m)}

structure Display (Z : Four) (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop where
  oriented : Orientable Z.pts
  excluded : ¬ FitsJ Z
  marked : ∃ (j : Emb Z D.O) (b : FreeGroup (Fin m) ≃* Z.π), j.f = id ∧
    Bijective j.π ∧ ExactSpectrum Z b p ∧ ∀ i, Meridian D.O (D.u i) (j.π (b (FreeGroup.of i)))

namespace Display

theorem witness (h : Display Z D p) : Nonempty (SpectrumWitness Z p) := by
  obtain ⟨_,_,_,_,hx,_⟩ := h.marked
  exact hx.witness h.oriented

/-- The choices of individual based meridians can be made independently. -/
theorem formula (h : Display Z D p) (j : Emb Z D.O) (hj : j.f = id) (bj : Bijective j.π)
    (μ : Fin m → Z.π) (hm : ∀ i, Meridian D.O (D.u i) (j.π (μ i))) :
    cyclicSurgery Z = divisorPairs (fun i => Group.Abelianization.of (μ i)) p := by
  obtain ⟨k,b,hk,_,hx,hb⟩ := h.marked
  refine hx.formula.trans ?_
  have eq (i : Fin m) : signedClass (homologyBasis b i) =
      signedClass (Group.Abelianization.of (μ i)) := by
    apply signedClass_eq_iff.mpr
    apply (Signed.map_iff (j.equiv bj).abelianizationCongr).mp
    change Signed (j.hOne (homologyBasis b i)) _
    rw [Emb.hOne_ext j k (by rw [hj,hk]; exact fun _ _ => rfl)]
    exact (hb i).homology_signed (hm i)
  ext z
  simp only [divisorPairs,mem_ofPred_eq,eq]

theorem interior (h : Display Z D p) (R : RestrictionInputs) (Q : ProductInputs)
    (hi : I.pts = int4 Z.pts) : Display I D p := by
  obtain ⟨k,b,hk,bk,hx,hb⟩ := h.marked
  obtain ⟨j,hj,bj⟩ := interior_inclusion Z Q hi
  refine ⟨R.dimension.orient j h.oriented,?_,k.comp j,_,?_,bk.comp bj,
    hx.interior R Q h.oriented j bj hi,?_⟩
  · intro f
    obtain ⟨A,_,r,ha,_,_,br⟩ := Q.collar Z
    exact h.excluded ((f.congr (by rw [ha,hi])).pullback r br.1)
  · change k.f ∘ j.f = id
    rw [hk,hj,id_comp]
  · intro i
    change Meridian D.O _ (k.π ((j.equiv bj) ((j.equiv bj).symm (b (FreeGroup.of i)))))
    rw [MulEquiv.apply_symm_apply]
    exact hb i

end Display

/-- Transfer the capped invariant using both the inclusion and the
embedded companion. No hypothesis asserts the disk spectrum. -/
theorem display_of_inclusion (P : SpectrumInputs) (h : Hypothesis11 K)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (S : Satellite K (axisWord p) U D)
    (j : Emb Z D.O) (hj : j.f = id) (bj : Bijective j.π) (sub : K.ext.pts ⊆ int4 Z.pts) :
    Display Z D p := by
  let R := P.links.recognition
  let A := P.links.satellite
  let dim := P.restriction.dimension
  have ho := dim.orient j (D.open_oriented R.link dim)
  have ne := (BrunnianWord.axis hm hp).1
  have no := excluded A.axis P.links.essential S h ne j hj bj sub
  obtain ⟨b,hb,ha,hx⟩ := S.exact_data P hm hp h
  obtain ⟨k,hk,bk⟩ := D.in_open R.link R.shapes.capFace
  let c := b.trans (k.equiv bk)
  have hc : MeridianBasis D.O D.u c :=
    hb.along k bk (fun _ => by rw [hk,id_comp]; exact fun _ _ => rfl)
  have hz := exact_intermediate P h hm hp (hx.open_complement R P.restriction k bk)
    j hj bj ho (ha.map k hk) sub
  refine ⟨ho,no,j,_,hj,bj,hz,fun i => ?_⟩
  change Meridian D.O _ ((j.equiv bj) ((j.equiv bj).symm (c (FreeGroup.of i))))
  rw [MulEquiv.apply_symm_apply]
  exact hc i

structure DiskSpectra (Z : Four) (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop where
  compact : Display Z D p
  interior : ∀ {I : Four}, I.pts = int4 Z.pts → Display I D p

theorem disk_spectra (P : SpectrumInputs) (h : Hypothesis11 K)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (S : Satellite K (axisWord p) U D)
    (j : Emb Z D.O) (hj : j.f = id) (bj : Bijective j.π) (sub : K.ext.pts ⊆ int4 Z.pts) :
    DiskSpectra Z D p := by
  have a := display_of_inclusion P h hm hp S j hj bj sub
  exact ⟨a,a.interior P.restriction P.links.recognition.product⟩

end Brunnian.Relative
