module

public import Brunnian.Paper.Companion
public import Brunnian.Paper.Hypothesis
public import Brunnian.Satellite.Volume

/-!
# Explicit witnesses for the Bing double application

After choosing the pattern we can orient its product identification
correctly while leaving the companion, its tube image and the exterior
fixed. The clasp and all the consequences in Theorem A hold together.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library KnotUnits

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity) (b : Bing.SmoothingThree)

include g s d l t r b

theorem bing_witness {M : Four} {K : Tubed M} (h : Hypothesis11 K)
    (P : Bing.Parameters) (D : Bing.Disks) (W : Fin 2 → Region)
    (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ (R : Bing.Rounding P D) (J : Tubed M) (U L : LinkData (Fin 2))
      (S : Satellite J Bing.word U L),
      (∀ i, closure (R.U i) ⊆ W i) ∧ Bing.ExactClasp P D R.pattern ∧
      (∀ i, IsEmb Bing.realProjection (R.pattern i) (plane 4)) ∧
      J.knot = K.knot ∧ J.ext = K.ext ∧ J.tube '' cap = K.tube '' cap ∧
      U.L = R.surface ∧ L.L = R.double J ∧ S.t = Round.h ∧ S.PreservesOrientation ∧
      EqOn (S.f ∘ Round.k) J.tube cap ∧ Hypothesis11 J ∧ TheoremAConclusion L U := by
  obtain ⟨R,x,y,z,_⟩ := bing_double_exact g s d l t r b h P D W hw hj
  obtain ⟨J,U,L,S,ek,ee,ec,eu,el,et,ep,ef,hj,ec'⟩ :=
    R.exotic_positive (g.theoremA s d l t r) (g.pattern b) h (Disks.standard_signs g.disks)
  exact ⟨R,J,U,L,S,x,y,z,ek,ee,ec,eu,el,et,(S.positive_iff_preserves g.disks).mp ep,ef,hj,ec'⟩

/-- The companion input is a bare smooth embedding with the two open
complement properties. The remaining choices use radius one half, angle
π/4 and the two specified polar disks. -/
theorem question_E_standard (e : EmbeddedCompanionExists) :
    ∃ (M : Four) (J : Tubed M) (R : Bing.Rounding Bing.Parameters.standard Bing.Disks.standard)
      (U L : LinkData (Fin 2)) (S : Satellite J Bing.word U L),
      Hypothesis11 J ∧ ExoticComponent J.knot ∧
      Bing.ExactClasp Bing.Parameters.standard Bing.Disks.standard R.pattern ∧
      U.L = R.surface ∧ L.L = R.double J ∧ S.t = Round.h ∧ S.PreservesOrientation ∧
      EqOn (S.f ∘ Round.k) J.tube cap ∧ TheoremAConclusion L U := by
  obtain ⟨M,K,h⟩ := (companion_iff_embedding t g.replace).mpr e
  obtain ⟨R,J,U,L,S,_,y,_,_,_,_,eu,el,et,ep,ef,hj,ec⟩ :=
    bing_witness g s d l t r b h Bing.Parameters.standard Bing.Disks.standard
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  exact ⟨M,J,R,U,L,S,hj,hj.exotic_component g t r s.collar,y,eu,el,et,ep,ef,ec⟩

end Brunnian.Paper
