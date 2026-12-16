module

public import Brunnian.TheoremA
public import Brunnian.Links.Independence

/-!
# Arbitrary tubular choices for a satellite image

The satellite map is specified first on the complement of an arbitrary
axis tube in the open complement. The data for its image need not use
the images of the original sphere tubes. We compare them after shrinking.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} [Finite ι] {D C U V' : LinkData ι} {M : Four} {K : Tubed M}
    {w : FreeGroup ι}

theorem Different.change_coordinates (h : Different D U) (R : RecognitionInputs)
    (hd : D.L = C.L) (hu : U.L = V'.L) : Different C V' := by
  obtain ⟨a⟩ := LinkData.change_coordinates R hd
  obtain ⟨b⟩ := LinkData.change_coordinates R hu
  exact ⟨fun e => h.exterior (a.exterior.diffeomorphic.trans (e.trans b.exterior.diffeomorphic.symm)),
    fun e => h.complement (a.complement.diffeomorphic.trans (e.trans b.complement.diffeomorphic.symm)),
    fun e => h.surgery (a.surgery.diffeomorphic.trans (e.trans b.surgery.diffeomorphic.symm)),
    by rw [← hd,← hu]; exact h.pair⟩

theorem TheoremAConclusion.change_coordinates (h : TheoremAConclusion D U)
    (R : RecognitionInputs) (hd : D.L = C.L) (hu : U.L = V'.L) : TheoremAConclusion C V' := by
  obtain ⟨a⟩ := LinkData.change_coordinates R hd
  obtain ⟨b⟩ := LinkData.change_coordinates R hu
  have x := a.exterior.diffeomorphic
  have o := a.complement.diffeomorphic
  have y := a.surgery.diffeomorphic
  have e := h.models
  obtain ⟨c,hc⟩ := h.compactBasis
  obtain ⟨d,he⟩ := h.meridians
  refine ⟨by rw [← hd,← hu]; exact h.exotic,⟨_,a.complement.basis he⟩,
    ⟨x.symm.homeomorphic.trans (e.exterior.trans b.exterior.diffeomorphic.homeomorphic),
    o.symm.homeomorphic.trans (e.complement.trans b.complement.diffeomorphic.homeomorphic),
    y.symm.homeomorphic.trans (e.surgery.trans b.surgery.diffeomorphic.homeomorphic),
    e.different.change_coordinates R hd hu⟩,⟨_,a.exterior.basis hc⟩,
    fun f => h.excluded.exterior (f.congr x),fun f => h.excluded.complement (f.congr o),
    fun f => h.excluded.surgery (f.congr y)⟩

/-- Satellite with an open-axis presentation, as in the introduction. All
tubular and ordinary surgery choices for the output are independent of f. -/
structure Presented (K : Tubed M) (w : FreeGroup ι) (U D : LinkData ι) where
  unlink : Spanned U.L (sphere 4)
  b : FreeGroup ι ≃* U.O.π
  basis : MeridianBasis U.O U.u b
  t : V → V
  tube : IsEmb t handle (int4 U.O.pts)
  axis : Represents U.O t (b w)
  f : V → V
  identify : IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap)
  image : ∀ i, f '' U.L i = D.L i

theorem Presented.adapt (s : Presented K w U D) (A : AxisInputs) (round : M.pts = sphere 4) :
    ∃ (V' C : LinkData ι) (S : Satellite K w V' C),
      V'.L = U.L ∧ C.L = D.L ∧ S.t = s.t ∧ S.f = s.f := by
  obtain ⟨V',a,ev,ha,ct,cw⟩ := U.tighten A.toRebaseInputs s.b s.basis s.tube s.axis
  obtain ⟨C,S,et,_,ef⟩ := satellite_from A.link A.shapes.capFace round
    (show Spanned V'.L (sphere 4) by rw [ev]; exact s.unlink) a ha ct cw s.identify
  exact ⟨V',C,S,ev,funext fun i => by rw [← S.component,ev,ef,s.image],et,ef⟩

/-- Theorem A with completely independent input and output neighborhoods. -/
theorem theorem_A_presented (P : TheoremAInputs) (s : Presented K w U D)
    (h : Hypothesis11 K) (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) :
    TheoremAConclusion D U := by
  obtain ⟨V',C,S,ev,ec,_⟩ := s.adapt P.satellite.axis h.1
  exact (theorem_A P S h hm hw).change_coordinates P.recognition ec ev

end Brunnian
