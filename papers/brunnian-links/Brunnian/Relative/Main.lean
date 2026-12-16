module

public import Brunnian.Relative.Obstruction
public import Brunnian.Relative.Proper
public import Brunnian.Relative.Parallel

/-!
# Relative construction for Corollary 4.5

The statement is uniform over all Brunnian words. It uses one fixed
chart for both copies of Δ. It also records the comparison to the open
spherical complement, so cyclic covers may use that same satellite.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

structure Inputs : Prop where
  axis : AxisChoice
  exterior : ExteriorInputs
  topological : TopologicalInputs
  move : CompactTubeMotion
  extension : FaceExtension
  essential : EssentialInputs

/-- The obstruction, relative isotopies and marked inclusion for a
satellite positioned in front of the fixed cap. -/
theorem InFront.conclusion {ι : Type} [Finite ι] {Δ : ι → Region} {M : Four} {J : Tubed M}
    {c : StandardChart Δ} {w : FreeGroup ι} {U D : LinkData ι} {S : Satellite J w U D}
    (pos : InFront c S) (P : Inputs) (hj : Hypothesis11 J) (hw : BrunnianWord w) :
    ∃ (Z : Four) (j : Emb Z D.O),
      DiskConclusion Δ (c.cut D) Z ∧ (c.double P.axis.disk).capWith Δ (c.cut D) = D.L ∧
      j.f = id ∧ Bijective j.π ∧ J.ext.pts ⊆ int4 Z.pts := by
  obtain ⟨g,m⟩ := S.top_map P.axis.axis P.topological hj.2.1
  obtain ⟨Z,j,ext,cpt,d,hi,bj,sub⟩ := pos.exterior P.axis P.exterior m
  have face := P.axis.recognition.shapes.capFace
  have no := excluded P.axis.axis P.essential S hj hw.1 j hi bj sub
  have diff := (nonstandard P.axis c no d).1
  exact ⟨Z,j,⟨pos.link P.axis.disk face,pos.boundary P.axis.disk face,
    pos.topological P.axis.disk face m,fun e => diff (open_of_pair e (c.cut_sub D)),
    pos.proper P.axis P.move P.extension hw,ext,cpt,d⟩,pos.capped P.axis.disk face,hi,bj,sub⟩


theorem geometry {ι : Type} [Finite ι] {Δ : ι → Region} {M : Four} {K : Tubed M}
    (P : Inputs) (c : StandardChart Δ) (h : Hypothesis11 K) (w : FreeGroup ι)
    (hw : BrunnianWord w) :
    ∃ (J : Tubed M) (U D : LinkData ι) (_S : Satellite J w U D) (L : ι → Region)
      (Z : Four) (j : Emb Z D.O),
      Hypothesis11 J ∧ DiskConclusion Δ L Z ∧ (c.double P.axis.disk).capWith Δ L = D.L ∧
      j.f = id ∧ Bijective j.π ∧ J.ext.pts ⊆ int4 Z.pts := by
  obtain ⟨J,U,D,S,hj,pos⟩ := satellite_in_front P.axis c h w
  obtain ⟨Z,j,f⟩ := pos.conclusion P hj hw
  exact ⟨J,U,D,S,c.cut D,Z,j,hj,f⟩

/-- Product version with arbitrary distinct points in the first factor.
The chart of the double is chosen once, before the word. -/
theorem parallel_geometry {ι : Type} [Finite ι] {Δ : ι → Region} {M : Four} {K : Tubed M}
    (P : Inputs) (E : NeatExtension) (d : ParallelDisks Δ) (h : Hypothesis11 K) :
    ∃ c : StandardChart Δ, ∀ w : FreeGroup ι, BrunnianWord w →
    ∃ (J : Tubed M) (U D : LinkData ι) (_S : Satellite J w U D) (L : ι → Region)
      (Z : Four) (j : Emb Z D.O),
      Hypothesis11 J ∧ DiskConclusion Δ L Z ∧ (c.double P.axis.disk).capWith Δ L = D.L ∧
      j.f = id ∧ Bijective j.π ∧ J.ext.pts ⊆ int4 Z.pts := by
  obtain ⟨c⟩ := d.standard E
  exact ⟨c,geometry P c h⟩

end Brunnian.Relative
