module

public import Brunnian.Satellite.Construction
public import Brunnian.Essential.Outside
public import Brunnian.Basis.Summands

/-!
# Compact inclusion after choosing smaller spherical tubes

The relative exterior was chosen inside the open spherical complement.
The spherical normal disks can now be shrunk so that this entire compact
set lies in the interior of the closed sphere-link exterior. Neither the
axis nor its word nor the companion identification changes.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits

variable {ι : Type} [Finite ι] {M Z : Four} {K : Tubed M} {U D : LinkData ι}
    {w : FreeGroup ι}

theorem Satellite.include_compact (S : Satellite K w U D) (P : AxisInputs)
    (j : Emb Z D.O) (hj : j.f = id) (bj : Bijective j.π) (hc : Z.Compact) :
    ∃ (U' D' : LinkData ι) (S' : Satellite K w U' D') (k : Emb Z D'.X),
      U'.L = U.L ∧ D'.L = D.L ∧ S'.t = S.t ∧ S'.f = S.f ∧
      k.f = id ∧ Bijective k.π ∧ Z.pts ⊆ int4 D'.X.pts := by
  have sub : Z.pts ⊆ D.O.pts := by
    have s := j.emb.maps
    rw [hj] at s
    exact s
  have free (i : ι) : Disjoint (D.u i '' belt) Z.pts :=
    disjoint_left.mpr fun _ hx hy => (D.Opts.le (sub hy)).2 (mem_iUnion.mpr ⟨i,hx⟩)
  choose r hr lr dr using fun i => Radial.radius P.shapes (D.tubes.emb i) hc.isClosed (free i)
  let u := fun i => U.u i ∘ Radial.shrink (r i)
  have small (i : ι) : u i '' cap ⊆ U.u i '' cap := by
    unfold u
    rw [image_comp]
    exact image_mono (Radial.emb (hr i) (lr i)).maps.image_subset
  have hu : Tubes cap (sphere 4) u :=
    ⟨fun i => (U.tubes.emb i).comp (Radial.emb (hr i) (lr i)),
      fun i j h => (U.tubes.disjoint h).mono (small i) (small j)⟩
  obtain ⟨U',eu⟩ := link_of_tubes P.link hu
  have same : U'.L = U.L := by
    funext i
    rw [LinkData.L,eu]
    exact image_congr fun z hz => congrArg (U.u i) (Radial.belt_fixed (r i) hz)
  have ht : IsEmb S.t handle (int4 U'.X.pts) := by
    apply S.tube.restrict Subset.rfl
    rw [U'.interior_eq P.shapes.capFace,eu]
    intro x hx
    refine ⟨S.solid.maps hx,?_⟩
    intro hit
    obtain ⟨i,hi⟩ := mem_iUnion.mp hit
    exact (S.pattern P.shapes.capFace i (small i hi)).2 ⟨x,hx,rfl⟩
  obtain ⟨v,hv,bv⟩ := U.in_open P.link P.shapes.capFace
  obtain ⟨v',hv',bv'⟩ := U'.in_open P.link P.shapes.capFace
  have d : IsDiff id U'.O.pts U.O.pts := by rw [U'.open_eq,U.open_eq,same]; exact .id _
  let i := Emb.ofMap U'.O U.O d.toIsEmb
  let a := i.comp v'
  have ha : a.f = id := hv'
  have ba := Partner.iso_comp i v' (i.bijective d) bv'
  let b := S.b.trans (v.equiv bv)
  let b' := b.trans (a.equiv ba).symm
  have bb : MeridianBasis U'.X U'.u b' := by
    intro l
    have mer : Meridian U.O (U.u l) (b (FreeGroup.of l)) :=
      ((S.basis l).map v).congr (by rw [hv,id_comp]; exact fun _ _ => rfl)
    exact Meridian.reflect a ba (by rw [ha,eu]; exact fun _ _ => rfl) (U'.peripheral l)
      (U.parallel_meridian l mer (hr l) (lr l))
  have ow : Represents U.O S.t (b w) := by
    have he := S.axis.map v
    rw [hv,id_comp] at he
    exact he
  have cw : Represents U'.X S.t (b' w) := Basis.through_puncture a ha ba ow
    (fun _ hz => inside_subset (ht.maps (Basis.core_subset hz)))
  obtain ⟨D',S',st,_,sf⟩ := satellite_from P.link P.shapes.capFace S.round
    (show Spanned U'.L (sphere 4) by rw [same]; exact S.unlink) b' bb ht cw S.identify
  have eq : D'.L = D.L := by
    funext l
    rw [← S'.component,← S.component,sf,same]
  have inside : Z.pts ⊆ int4 D'.X.pts := by
    rw [D'.interior_eq P.shapes.capFace]
    intro x hx
    refine ⟨(D.open_eq.le (sub hx)).1,?_⟩
    intro hit
    obtain ⟨l,hl⟩ := mem_iUnion.mp hit
    have endp : D'.u l = D.u l ∘ Radial.shrink (r l) := by
      rw [S'.coordinates,sf,eu,S.coordinates]
      rfl
    rw [endp] at hl
    exact disjoint_left.mp (dr l) hl hx
  have de : IsDiff id D.O.pts D'.O.pts := by rw [D'.open_eq,D.open_eq,eq]; exact .id _
  let g := Emb.ofMap D.O D'.O de.toIsEmb
  let m := g.comp j
  have bm := Partner.iso_comp g j (g.bijective de) bj
  have hm : m.f = id := hj
  obtain ⟨e,he,be⟩ := D'.in_open P.link P.shapes.capFace
  obtain ⟨k,hk,bk⟩ := m.factor_bijective bm e he be (by rw [hm]; exact inside.trans inside_subset)
  exact ⟨U',D',S',k,same,eq,st,sf,hk.trans hm,bk,inside⟩

end Brunnian
