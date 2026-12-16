module

public import Brunnian.Relative.ClosedSplit
public import Brunnian.Relative.Neighborhood
public import Brunnian.Satellite.Construction
public import Brunnian.Links.Deletion

/-!
# Choosing the axis in the positive half

Choose an axis for the whole word in the complement of the disks, then
shrink the spherical tubes while preserving the axis and its basing.
The identification fixes an open neighborhood of the negative hemisphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

structure AxisChoice : Prop where
  recognition : RecognitionInputs
  disk : DiskFacts
  models : TubedComplementModels
  ambient : SphereDisks
  motion : MotionInputs
  dim : DimensionInputs
  realize : RealizeCircles

theorem AxisChoice.axis (P : AxisChoice) : AxisInputs :=
  ⟨⟨P.recognition.link, P.recognition.std, P.recognition.shapes⟩, P.recognition.product, P.motion⟩

variable {ι : Type} {Δ : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {t : ι → ℝ}

/-- Geometric conditions on the satellite. Both the original standard
chart and the image of every point in a neighborhood of the cap are fixed. -/
structure InFront (c : StandardChart Δ) (S : Satellite K w U D) : Prop where
  source : U.L = fun i => slice (c.t i)
  north : S.t '' handle ⊆ sphere 4 \ minus
  fixed : ∃ W : Region, IsOpen W ∧ minus ⊆ W ∧ EqOn S.f id (sphere 4 ∩ W)

theorem front_interior (P : DiskFacts) {B : Four}
    (hb : B.pts = plus \ omitted t) (hd : bd4 B.pts = equator \ omitted t) :
    int4 B.pts = int4 plus \ omitted t := by
  ext x
  constructor
  · intro h
    have xh := hb.le (inside_subset h)
    refine ⟨?_, xh.2⟩
    by_contra hn
    exact (hd.ge ⟨(boundary_plus P).le ⟨xh.1,hn⟩,xh.2⟩).2 h
  · rintro ⟨hx,hn⟩
    by_contra h
    exact ((boundary_plus P).ge (hd.le ⟨hb.ge ⟨inside_subset hx,hn⟩,h⟩).1).2 hx

theorem front_group [Finite ι] (P : AxisChoice)
    (hpos : PositiveDisks (fun i => front (t i))) (hL : U.L = fun i => slice (t i)) :
    ∃ (B : Four) (j : Emb B U.O), B.pts = plus \ omitted t ∧
      int4 B.pts = int4 plus \ omitted t ∧ j.f = id ∧ Bijective j.π := by
  have hO : U.O.pts = sphere 4 \ omitted t := by rw [U.open_eq,hL]; rfl
  obtain ⟨B,j,hB,hd,hj,bj⟩ := positive_iso_closed P.models hpos hO
  exact ⟨B,j,hB,front_interior P.disk hB hd,hj,bj⟩

theorem orient_of_subset (P : AxisChoice) {B : Four} (hs : B.pts ⊆ sphere 4) :
    Orientable B.pts := by
  obtain ⟨S,hS,hc,_⟩ := P.recognition.link.round
  have h : IsJ 0 S := ⟨hc, by rw [WithHandles,hS]⟩
  exact P.dim.orient (Emb.incl B S (hs.trans hS.ge)) (P.dim.jOriented h)

/-- Realize any prescribed spherical group element by an embedded tube
wholly inside the positive disk complement. -/
theorem choose_positive [Finite ι] (P : AxisChoice) (c : StandardChart Δ)
    (hL : U.L = fun i => slice (c.t i)) (x : U.O.π) :
    ∃ u, IsEmb u handle (int4 U.O.pts) ∧ Represents U.O u x ∧
      u '' handle ⊆ sphere 4 \ minus := by
  obtain ⟨B,j,hB,hd,hj,bj⟩ := front_group P c.positive hL
  have ho := orient_of_subset P (hB.le.trans (sdiff_subset.trans plus_sub))
  obtain ⟨u,hu,hr⟩ := realize_one P.realize ho ((j.equiv bj).symm x)
  have e := (j.equiv bj).apply_symm_apply x
  have rep := hr.map j
  change j.π ((j.equiv bj).symm x) = x at e
  rw [hj,id_comp,e] at rep
  have im : MapsTo id (int4 B.pts) (int4 U.O.pts) := hj ▸ P.dim.interior j
  have ins : u '' handle ⊆ sphere 4 \ minus := by
    rw [← inside_plus P.disk]
    exact hu.maps.image_subset.trans (hd.le.trans sdiff_subset)
  exact ⟨u,hu.restrict Subset.rfl (fun _ h => im (hu.maps h)),rep,ins⟩

theorem satellite_in_front [Finite ι] (P : AxisChoice) (c : StandardChart Δ)
    (h : Hypothesis11 K) (w : FreeGroup ι) :
    ∃ (J : Tubed M) (U D : LinkData ι) (S : Satellite J w U D),
      Hypothesis11 J ∧ InFront c S := by
  obtain ⟨V,hV⟩ := link_of_system P.recognition.link c.unlink.system
  have un : Spanned V.L (sphere 4) := by rw [hV]; exact c.unlink
  obtain ⟨b,hb⟩ := V.open_basis P.recognition.link P.recognition.shapes.capFace
    (V.standard P.recognition un).2
  obtain ⟨u,hu,rep,ins⟩ := choose_positive P c hV (b w)
  obtain ⟨U,a,eq,ba,ht,hw⟩ := V.tighten P.axis.toRebaseInputs b hb hu rep
  have un' : Spanned U.L (sphere 4) := by rw [eq]; exact un
  obtain ⟨s,hs,hs',free⟩ := lower_buffer
    (P.recognition.std.compact.image_of_continuousOn hu.smooth.continuousOn) ins
  have sub : lowerBall s ⊆ sphere 4 := fun _ hx => hx.1
  obtain ⟨J,D,S,hJ,st,_,fix⟩ := satellite_fixed P.axis P.ambient h un' a ba ht hw sub
    ⟨_,below_diff hs hs'⟩ free
  obtain ⟨W,ho,hm,hl⟩ := lower_open hs
  exact ⟨J,U,D,S,hJ,eq.trans hV,by rw [st]; exact ins,W,ho,hm,fix.mono hl⟩

end Brunnian.Relative

