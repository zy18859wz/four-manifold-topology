module

public import Brunnian.Cyclic.Lower
public import Brunnian.Cyclic.Closed

/-!
# The exact cyclic surgery invariant

All equalities concern the actual invariant of Definition 4.2. On the
interior, meridians are read through the inclusion, since the boundary
where the tubes are parametrized is absent.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {m : ℕ} {p : Fin m → ℕ} {M : Four} {K : Tubed M}
    {U D : LinkData (Fin m)}

/-- Meridian coordinates in a pointed realization of the interior. -/
def InteriorFormula (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop :=
  ∀ {I : Four}, I.pts = int4 D.X.pts →
    ∃ j : Emb I D.X, j.f = id ∧ Bijective j.π ∧
      (∃ b : FreeGroup (Fin m) ≃* I.π, ExactSpectrum I b p ∧
        ∀ i, Meridian D.X (D.u i) (j.π (b (FreeGroup.of i)))) ∧
      ∀ μ : Fin m → I.π, (∀ i, Meridian D.X (D.u i) (j.π (μ i))) →
        cyclicSurgery I = divisorPairs (fun i => Group.Abelianization.of (μ i)) p

theorem MeridianFormula.interior (h : MeridianFormula D.X D.u p)
    (P : RestrictionInputs) (R : RecognitionInputs) : InteriorFormula D p := by
  obtain ⟨b,hb,hx⟩ := h.1
  intro I hi
  obtain ⟨j,hj,bj⟩ := interior_inclusion D.X R.product hi
  let c := b.trans (j.equiv bj).symm
  have hc : ExactSpectrum I c p :=
    hx.interior P R.product (D.oriented R.link P.dimension) j bj hi
  have he (i : Fin m) : Meridian D.X (D.u i) (j.π (c (FreeGroup.of i))) := by
    have e : j.π (c (FreeGroup.of i)) = b (FreeGroup.of i) :=
      (j.equiv bj).apply_symm_apply _
    rw [e]
    exact hb i
  refine ⟨j,hj,bj,⟨c,hc,he⟩,fun μ hμ => hc.formula.trans ?_⟩
  have eq (i : Fin m) : signedClass (homologyBasis c i) =
      signedClass (Group.Abelianization.of (μ i)) :=
    signedClass_eq_iff.mpr ((Signed.map_iff (j.equiv bj).abelianizationCongr).mp
      ((he i).homology_signed (hμ i)))
  ext z
  simp only [divisorPairs,mem_ofPred_eq,eq]

structure Spectra (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop where
  exterior : MeridianFormula D.X D.u p
  complement : MeridianFormula D.O D.u p
  surgery : MeridianFormula D.Y D.v p
  interior : InteriorFormula D p

/-- Theorem 4.4. The signed divisors in the formula are unchanged if
any of the meridian orientations or paths are changed independently. -/
theorem theorem_4_4 (P : SpectrumInputs) (S : Satellite K (axisWord p) U D)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (h : Hypothesis11 K) : Spectra D p := by
  let R := P.links.recognition
  obtain ⟨b,hb,_,hx⟩ := S.exact_data P hm hp h
  obtain ⟨j,hj,bj⟩ := D.in_open R.link R.shapes.capFace
  obtain ⟨k,bk,he,_⟩ := D.in_surgery R.basis.surgery R.std
  have fx := hx.meridian_formula hb
  have fo := (hx.open_complement R P.restriction j bj).meridian_formula
    (hb.along (a' := D.u) j bj (fun i => by rw [hj,id_comp]; exact fun _ _ => rfl))
  have fy := (S.surgery_exact P hm hp h.2.1 hb hx k bk he).meridian_formula
    (hb.along k bk he)
  exact ⟨fx,fo,fy,fx.interior P.restriction R⟩

/-- A general transfer criterion. Restriction supplies all the divisors.
The embedded piece in the source rules out any new pair. -/
theorem exact_intermediate (P : SpectrumInputs) (h : Hypothesis11 K)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) {X Z : Four}
    {b : FreeGroup (Fin m) ≃* X.π} (hx : ExactSpectrum X b p)
    (j : Emb Z X) (hj : j.f = id) (bj : Bijective j.π) (ho : Orientable Z.pts)
    (ha : IncludedGenerator K.ext X (b (axisWord p))) (hi : K.ext.pts ⊆ int4 Z.pts) :
    ExactSpectrum Z (b.trans (j.equiv bj).symm) p := by
  let A := P.links
  let E := A.essential
  let c := b.trans (j.equiv bj).symm
  have a : Carries K.ext Z (c (axisWord p)) :=
    (ha.restrict j hj bj (hi.trans inside_subset)).carries hi
  intro v d
  refine ⟨spectrum_upper P.restriction E.lift.cut K.compact (h.boundary E.lift.cut)
    (h.obstruction E) ho hm hp c a,fun hv => ?_⟩
  apply restrict_detects P.restriction j bj ho
  rw [j.hOne_inverse_basis bj]
  exact (hx v d).mpr hv

end Brunnian
