module

public import Brunnian.Links.Shrink
public import Brunnian.Links.Cores

/-!
# Choosing normal coordinates after an axis is fixed

The order of choices in the introduction is allowed. Start in the open
complement with any basis of meridians. Shrink only the sphere tubes, so
the given framed axis is unchanged, including its position in any prescribed
subset. No change in the word is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

structure RebaseInputs : Prop where
  link : LinkInputs
  std : HandleFacts
  shapes : LinkShapes

variable {ι : Type} [Finite ι] (D : LinkData ι)

theorem LinkData.tighten (P : RebaseInputs)
    (b : FreeGroup ι ≃* D.O.π) (hb : MeridianBasis D.O D.u b)
    {t : V → V} (ht : IsEmb t handle (int4 D.O.pts)) {w : FreeGroup ι}
    (hw : Represents D.O t (b w)) :
    ∃ (U : LinkData ι) (a : FreeGroup ι ≃* U.X.π),
      U.L = D.L ∧ MeridianBasis U.X U.u a ∧ IsEmb t handle (int4 U.X.pts) ∧
      Represents U.X t (a w) := by
  have hc := (P.std.compact.image_of_continuousOn ht.smooth.continuousOn).isClosed
  have hd (i : ι) : Disjoint (D.u i '' belt) (t '' handle) := by
    refine disjoint_left.mpr fun _ hx hy => ?_
    exact (D.Opts.le ((Partner.emb_region ht).maps.image_subset hy)).2
      (mem_iUnion.mpr ⟨i,hx⟩)
  choose r hr lr dr using fun i => Radial.radius P.shapes (D.tubes.emb i) hc (hd i)
  let u := fun i => D.u i ∘ Radial.shrink (r i)
  have hu : Tubes cap (sphere 4) u := by
    refine ⟨fun i => (D.tubes.emb i).comp (Radial.emb (hr i) (lr i)),?_⟩
    have sub (i : ι) : u i '' cap ⊆ D.u i '' cap := by
      unfold u
      rw [image_comp]
      exact image_mono (Radial.emb (hr i) (lr i)).maps.image_subset
    exact fun i j h => (D.tubes.disjoint h).mono (sub i) (sub j)
  obtain ⟨U,eu⟩ := link_of_tubes P.link hu
  have he : U.L = D.L := by
    funext i
    rw [LinkData.L,eu]
    exact image_congr (fun z hz => congrArg (D.u i) (Radial.belt_fixed (r i) hz))
  have ho : U.O.pts = D.O.pts := by rw [U.open_eq,D.open_eq,he]
  have hm : IsEmb t handle (int4 U.X.pts) := by
    apply ht.restrict Subset.rfl
    rw [U.interior_eq P.shapes.capFace,eu]
    intro z hz
    refine ⟨(D.Opts.le (inside_subset (ht.maps hz))).1,?_⟩
    intro ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact disjoint_left.mp (dr i) hi ⟨z,hz,rfl⟩
  obtain ⟨j,hj,bj⟩ := U.in_open P.link P.shapes.capFace
  have d : IsDiff id U.O.pts D.O.pts := by rw [ho]; exact .id _
  let k := Emb.ofMap U.O D.O d.toIsEmb
  let i := k.comp j
  have hi : i.f = id := hj
  have bi := Partner.iso_comp k j (k.bijective d) bj
  let a := b.trans (i.equiv bi).symm
  refine ⟨U,a,he,?_,hm,Basis.through_puncture i hi bi hw
    (fun _ hz => inside_subset (hm.maps (Basis.core_subset hz)))⟩
  intro l
  have mer := D.parallel_meridian l (hb l) (hr l) (lr l)
  exact Meridian.reflect i bi (by rw [hi,eu]; exact fun _ _ => rfl) (U.peripheral l) mer

end Brunnian
