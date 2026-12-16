module

public import Brunnian.Paper.SectionThree
public import Brunnian.Satellite.Volume
public import Brunnian.Links.Orientation

/-!
# Building the satellite with prescribed open-complement data

Choose the unlink, meridional marking and word first. The axis may
be chosen arbitrarily among tubes representing that word. The
identification with the companion tube preserves ambient orientation
on every test disk. Only the final conclusions use (1.1).
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Library

variable {ι : Type} [Finite ι] {M : Four} {U D : LinkData ι} {K : Tubed M}
    {w : FreeGroup ι} {b : FreeGroup ι ≃* U.O.π} {a f : V → V}

/-- Construct all the output models for any identification and a given
axis tube. The auxiliary sphere tubes are tightened inside the open
complement and play no part in the specified input. -/
theorem Presented.of_identification (P : AxisInputs) (round : M.pts = sphere 4)
    (un : Spanned U.L (sphere 4)) (hb : MeridianBasis U.O U.u b)
    (ha : IsEmb a handle (int4 U.O.pts)) (hw : Represents U.O a (b w))
    (hf : IsDiff f (sphere 4 \ a '' int4 handle) (K.tube '' cap)) :
    ∃ (C : LinkData ι) (S : Presented K w U C), S.b = b ∧ S.t = a ∧ S.f = f := by
  obtain ⟨V',d,e,hd,t,r⟩ := U.tighten P.toRebaseInputs b hb ha hw
  obtain ⟨C,T,_,_,j⟩ := satellite_from P.link P.shapes.capFace round
    (show Spanned V'.L (sphere 4) by rw [e]; exact un) d hd t r hf
  have z (i : ι) : f '' U.L i = C.L i := by rw [← T.component,j,e]
  exact ⟨C,⟨un,b,hb,a,ha,hw,f,hf,z⟩,rfl,rfl,rfl⟩

namespace Paper

variable (g : Geometry) (t : Surfaces) (c : SmoothCollars)

include g t c in
/-- Fix even the entire solid axis. This statement has no hypothesis on
the group or smooth type of the companion exterior. -/
theorem satellite_on_axis (K : Tubed M) (round : M.pts = sphere 4)
    (un : Spanned U.L (sphere 4)) (hb : MeridianBasis U.O U.u b)
    (ha : IsEmb a handle (int4 U.O.pts)) (hw : Represents U.O a (b w)) :
    ∃ (C : LinkData ι) (S : Presented K w U C), S.b = b ∧ S.t = a ∧
      PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle) := by
  let P := g.axes t c
  have h : IsEmb a handle (sphere 4) :=
    Partner.emb_target (Partner.emb_region ha) (U.Opts.le.trans sdiff_subset)
  obtain ⟨f,hf,v⟩ := positive_identification P (Disks.standard_signs g.disks) round K h
  obtain ⟨C,S,p,q,r⟩ := Presented.of_identification P round un hb ha hw hf
  refine ⟨C,S,p,q,?_⟩
  rw [q,r]
  exact v.preserves g.disks (cap_domain (axis_exterior P h).symm) sdiff_subset
    (Partner.emb_target hf.toIsEmb (K.emb.maps.image_subset.trans round.le))

include g t c in
theorem satellite_on_word (l : CircleNeighborhoods)
    (K : Tubed M) (round : M.pts = sphere 4)
    (un : Spanned U.L (sphere 4)) (hb : MeridianBasis U.O U.u b) (w : FreeGroup ι) :
    ∃ (C : LinkData ι) (S : Presented K w U C), S.b = b ∧
      PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle) := by
  obtain ⟨a,h,k⟩ := realize_one (standard_realize g.trans l) U.complement_orientable (b w)
  obtain ⟨C,S,p,_,q⟩ := satellite_on_axis g t c K round un hb h k
  exact ⟨C,S,p,q⟩

include g t in
theorem construct_A (s : Smoothing) (d : Doubles) (l : Lifting) (r : Rigidity)
    (h : Hypothesis11 K) (un : Spanned U.L (sphere 4))
    (hb : MeridianBasis U.O U.u b) (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) :
    ∃ (C : LinkData ι) (S : Presented K w U C), S.b = b ∧
      PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle) ∧
      TheoremAConclusion C U := by
  obtain ⟨C,S,p,q⟩ := satellite_on_word g t s.collar l.circles K h.1 un hb w
  exact ⟨C,S,p,q,theorem_A g s d l t r S h hm hw⟩

end Paper
end Brunnian
