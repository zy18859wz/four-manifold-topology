module

public import Brunnian.Relative.CommonPattern

/-!
# Literal capping for the original, unmoved companion

The common ambient motion in the relative construction is independent of
the word. Apply its inverse to both charts of the double. In those fixed
charts each cap is literally a satellite for the supplied companion K,
with the very same axis and based pattern. We record the ambient motion
on the compact exteriors as well.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Uniform
open Set Function KnotUnits

variable {ι : Type} {M : Four} {K J : Tubed M} {w : FreeGroup ι}
    {U D E : LinkData ι} {Z : Four}

/-- A smooth double in the sphere without privileging either coordinate
hemisphere. Each map acts on an entire closed ball. -/
structure BallPair where
  north : V → V
  south : V → V
  first : IsEmb north (disk 4) (sphere 4)
  second : IsEmb south (disk 4) (sphere 4)
  agree : EqOn north south (sphere 3)
  all : north '' disk 4 ∪ south '' disk 4 = sphere 4
  seam : north '' disk 4 ∩ south '' disk 4 = north '' sphere 3

def BallPair.capWith (d : BallPair) (Δ L : ι → Region) (i : ι) : Region :=
  d.north '' L i ∪ d.south '' Δ i

variable (H : Motion true (sphere 4) ∅)

def backMap := (H.symm (empty_subset _)).last

theorem back_diff : IsDiff (backMap H) (sphere 4) (sphere 4) :=
  (H.symm (empty_subset _)).diff (empty_subset _)

theorem back_left : LeftInvOn (backMap H) H.last (sphere 4) := H.left_last (empty_subset _)

theorem back_right : LeftInvOn H.last (backMap H) (sphere 4) :=
  (H.symm (empty_subset _)).left_last (empty_subset _)

def original (d : DoubleChart) : BallPair where
  north := backMap H ∘ d.north
  south := backMap H ∘ d.south
  first := (back_diff H).toIsEmb.comp (Partner.emb_target d.northDiff.toIsEmb plus_sub)
  second := (back_diff H).toIsEmb.comp (Partner.emb_target d.southDiff.toIsEmb minus_sub)
  agree := fun _ hz => congrArg (backMap H) (d.same hz)
  all := by
    rw [image_comp,image_comp,d.northDiff.image,d.southDiff.image,← image_union,
      Relative.union,(back_diff H).image]
  seam := by
    have eq : d.north '' sphere 3 = equator := by
      rw [← standard_disks.edge4,← boundary_plus standard_disks]
      exact d.northDiff.image_edge 4
    rw [image_comp,image_comp,image_comp,d.northDiff.image,d.southDiff.image,eq]
    exact ((back_diff H).inj.image_inter plus_sub minus_sub).symm

theorem original_cap (d : DoubleChart) (Δ L : ι → Region) (i : ι) :
    (original H d).capWith Δ L i = backMap H '' d.capWith Δ L i := by
  change (backMap H ∘ d.north) '' L i ∪ (backMap H ∘ d.south) '' Δ i =
    backMap H '' (d.north '' L i ∪ d.south '' Δ i)
  rw [image_comp,image_comp,image_union]

/-- Exact comparison, with coordinates on every link tube. -/
structure Returned (S : Satellite J w U D) (R : Satellite K w U E) : Prop where
  basis : R.b = S.b
  axis : R.t = S.t
  positive : R.Positive
  identification : EqOn (H.last ∘ R.f) S.f (sphere 4 \ S.t '' int4 handle)
  tubes : ∀ i, EqOn (H.last ∘ E.u i) (D.u i) cap
  link : ∀ i, E.L i = backMap H '' D.L i
  exterior : IsDiff (backMap H) D.X.pts E.X.pts
  companion : H.last '' K.ext.pts = J.ext.pts

theorem companion_exterior (h : Hypothesis11 K) (move : J.tube = H.last ∘ K.tube) :
    H.last '' K.ext.pts = J.ext.pts := by
  have hd : IsDiff H.last M.pts M.pts := by rw [h.1]; exact H.diff (empty_subset _)
  rw [K.extPts,J.extPts,move,image_comp,hd.inj.image_sdiff_subset
    ((image_mono inside_subset).trans K.emb.maps.image_subset),hd.image]

theorem return_satellite [Finite ι] (P : AxisChoice) (h : Hypothesis11 K)
    (move : J.tube = H.last ∘ K.tube) {Δ : ι → Region} {c : StandardChart Δ}
    (S : Satellite J w U D) (pos : InFront c S) :
    ∃ (E : LinkData ι) (R : Satellite K w U E), Returned H S R := by
  have e : backMap H '' (J.tube '' cap) = K.tube '' cap := by
    rw [move,image_comp]
    exact LeftInvOn.undo_image (back_left H) (K.emb.maps.image_subset.trans h.1.le) rfl
  have d := (back_diff H).toIsEmb.on_image S.knot_region e
  obtain ⟨E,R,rt,rb,rf⟩ := satellite_from P.recognition.link P.recognition.shapes.capFace
    h.1 S.unlink S.b S.basis S.tube S.axis (d.comp S.identify)
  have tube (i : ι) : E.u i = backMap H ∘ D.u i := by
    rw [R.coordinates,S.coordinates,rf]
    rfl
  have fp : R.Positive := by
    refine ⟨Stereo.ball (-1),H.symm (empty_subset _),?_,?_⟩
    · rw [rt]
      exact Partner.emb_target chart_minus.toIsEmb pos.lower_out
    intro x hx
    rw [rf]
    exact congrArg (backMap H) (pos.lower_fixed (chart_minus.maps hx)).symm
  refine ⟨E,R,rb,rt,fp,?_,?_,?_,?_,companion_exterior H h move⟩
  · rw [rf]
    exact fun _ hx => back_right H (S.to_sphere.maps hx)
  · intro i
    rw [tube]
    exact fun _ hx => back_right H (D.tubes.maps i hx)
  · intro i
    rw [LinkData.L,LinkData.L,tube,image_comp]
  · apply (back_diff H).toIsEmb.on_image D.exterior_sub
    have sub : (⋃ i, D.u i '' int4 cap) ⊆ sphere 4 := iUnion_subset fun i =>
      (image_mono inside_subset).trans (D.tubes.maps i).image_subset
    rw [E.Xpts,D.Xpts,drill,drill,(back_diff H).inj.image_sdiff_subset sub,
      (back_diff H).image,image_iUnion]
    exact congrArg (sphere 4 \ ·) (iUnion_congr fun i => by rw [tube,image_comp])

variable {H}

theorem Returned.disk_exterior {S : Satellite J w U D} {R : Satellite K w U E}
    (r : Returned H S R) (i : Emb Z D.X) (hi : i.f = id) (bi : Bijective i.π)
    (fit : Z.pts ⊆ int4 D.X.pts) (sub : J.ext.pts ⊆ int4 Z.pts) :
    ∃ j : Emb Z E.X, j.f = backMap H ∧ Bijective j.π ∧
      j.f '' Z.pts ⊆ int4 E.X.pts ∧ K.ext.pts ⊆ j.f '' int4 Z.pts := by
  let k := Emb.ofMap D.X E.X r.exterior.toIsEmb
  have eq : (k.comp i).f = backMap H := by
    change backMap H ∘ i.f = _
    rw [hi,comp_id]
  refine ⟨k.comp i,eq,(k.bijective r.exterior).comp bi,?_,?_⟩
  · rw [eq]
    exact (image_mono fit).trans (r.exterior.on_inside 4).maps.image_subset
  · rw [eq]
    intro x hx
    have he := sub (r.companion.le (mem_image_of_mem H.last hx))
    exact ⟨_,he,back_left H (S.round.le (K.exterior_subset hx))⟩

end Brunnian.Relative.Uniform

namespace Brunnian
open Set Function KnotUnits Relative Relative.Uniform

/-- A single choice of the two balls identifies the capped family
literally with satellites for the initially supplied, unmoved K. -/
theorem corollary_4_5_original {M : Four} {K : Tubed M} {m : ℕ} {Δ : Fin m → Region}
    (P : SpectrumInputs) (R : Relative.Inputs) (Q : Disks.Parametrized)
    (h : Hypothesis11 K) (hm : 2 ≤ m) (c : StandardChart Δ) :
    ∃ (T : Pattern c) (H : Motion true (sphere 4) ∅) (L : ℕ → Fin m → Region) (Z : ℕ → Four)
      (E : ℕ → LinkData (Fin m))
      (S : ∀ n, Satellite K (axisWord (axisFamily m n)) T.U (E n)),
      DiskFamily Δ L Z ∧ SphereFamily E (fun _ => T.U) ∧
      ∀ n, (S n).b = T.b ∧ (S n).Positive ∧
        IsEmb (S n).t handle (int4 T.A.pts) ∧
        Represents T.A (S n).t (T.a (axisWord (axisFamily m n))) ∧
        (original H (c.double R.axis.disk)).capWith Δ (L n) = (E n).L ∧
        ∃ j : Emb (Z n) (E n).X, j.f = backMap H ∧ Bijective j.π ∧
          j.f '' (Z n).pts ⊆ int4 (E n).X.pts ∧ K.ext.pts ⊆ j.f '' int4 (Z n).pts := by
  obtain ⟨T,J,H,D,Z,S,move,_,x,_,family⟩ := corollary_4_5_uniform P R Q h hm c
  choose E U r using fun n => return_satellite H R.axis h move (S n) (x n).1.position
  refine ⟨T,H,fun n => c.cut (D n),Z,E,U,family,
    sphere_family P hm (K := fun _ => K) (fun _ => h) U,?_⟩
  intro n
  obtain ⟨a,b⟩ := x n
  obtain ⟨k,hk,bk,fit⟩ := b.inclusion
  refine ⟨(r n).basis.trans a.basis,(r n).positive,?_,?_,?_,
    (r n).disk_exterior k hk bk fit b.inside⟩
  · rw [(r n).axis]
    exact a.tube
  · rw [(r n).axis]
    exact a.axis
  · funext i
    rw [original_cap,b.cap,(r n).link]

end Brunnian
