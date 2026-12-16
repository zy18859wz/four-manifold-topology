module

public import Brunnian.Satellite.Cut

/-!
# The separating subgroup viewed from the outside

This calculation makes no assumption on the companion group. From the
outside, the seam inclusion sends a generator to the axis word, for a
suitable basing. All meridian coordinates of the original link are
retained on that same outside.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Satellite
open Set Function KnotUnits

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} (S : Satellite K w U D)

/-- The outside of E with the actual inverse identification into the
unlink exterior. The maps are specified on the entire closed outside. -/
structure Outside (S : Satellite K w U D) where
  B : Four
  i : Emb B U.X
  pts : B.pts = D.X.pts \ int4 K.ext.pts
  iso : Bijective i.π
  left : LeftInvOn i.f S.f (U.X.pts \ S.t '' int4 handle)
  right : LeftInvOn S.f i.f B.pts

theorem outside (P : AxisInputs) (op : SurgeryInputs) : Nonempty (Outside S) := by
  have T : Tubes handle U.X.pts (fun _ : Unit => S.t) :=
    ⟨fun _ => S.tube,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨A,j,hA,hj,bj⟩ := op.drillIso U.X T
  rw [drill_single] at hA
  have hd : IsDiff S.f A.pts (D.X.pts \ int4 K.ext.pts) := by
    rw [hA]
    exact S.exterior_replace P
  obtain ⟨B,hB⟩ := Partner.model_image hd
  rw [← hB] at hd
  obtain ⟨p,hp,hl,hr⟩ := hd.inverse_exists
  let k := Emb.ofMap B A hp.toIsEmb
  have he : (j.comp k).f = p := by change j.f ∘ p = _; rw [hj,id_comp]
  rw [hA] at hl
  exact ⟨⟨B,j.comp k,hB,Partner.iso_comp j k bj (k.bijective hp),he.symm ▸ hl,he.symm ▸ hr⟩⟩

namespace Outside

variable {S} (O : Outside S)

theorem forward (P : AxisInputs) :
    IsDiff S.f (U.X.pts \ S.t '' int4 handle) O.B.pts := by
  rw [O.pts]
  exact S.exterior_replace P

theorem peripheral (P : AxisInputs) (j : ι) : IsEmb (D.u j) seam O.B.pts ∧
    EqOn (O.i.f ∘ D.u j) (U.u j) seam := by
  have sub : MapsTo (U.u j) seam (U.X.pts \ S.t '' int4 handle) :=
    fun z hz => ⟨(U.peripheral j).maps hz,(S.pattern_sub P.shapes.capFace j
      ⟨z,seam_subset_cap hz,rfl⟩).2⟩
  rw [S.coordinates]
  exact ⟨(O.forward P).toIsEmb.comp ((U.peripheral j).restrict Subset.rfl sub),
    fun _ hz => O.left (sub hz)⟩

theorem meridians (P : AxisInputs) : MeridianBasis O.B D.u (S.b.trans (O.i.equiv O.iso).symm) :=
  fun j => Meridian.reflect O.i O.iso (O.peripheral P j).2 (O.peripheral P j).1 (S.basis j)

theorem seam_sub (P : AxisInputs) : bd4 K.ext.pts ⊆ O.B.pts := by
  rw [O.pts]
  exact fun _ hz => ⟨inside_subset (S.companion_inside P (edge_subset hz)),hz.2⟩

theorem on_seam (P : AxisInputs) : IsDiff O.i.f (bd4 K.ext.pts) (S.t '' seam) := by
  have f := S.seam_image P
  have d : S.t '' seam ⊆ U.X.pts \ S.t '' int4 handle := by
    intro x hx
    exact ⟨inside_subset (S.tube.maps.image_subset (image_mono seam_subset_handle hx)),
      ((S.overlap P).ge hx).2.2⟩
  exact O.i.emb.on_image (O.seam_sub P) (LeftInvOn.undo_image O.left d f)

/-- The meridian in the common face is read as the axis, with an explicit
conjugator accounting for the different choices of base paths. -/
theorem read_axis (P : AxisInputs) {R : Body 3} (hR : R.pts = bd4 K.ext.pts)
    (l : Emb R O.B) (hl : l.f = id) :
    ∃ (z : Zed ≃* R.π) (g : U.X.π),
      O.i.π (l.π (z zGen)) = g * S.b w * g⁻¹ := by
  obtain ⟨H,a,e,hH,ha,he⟩ := S.axis.tubeWord P.std (Partner.emb_region S.tube)
  obtain ⟨p,hp,_,hr⟩ := (S.solid.onto_image.restrict_image seam_subset_handle).inverse_exists
  have d : IsDiff (p ∘ O.i.f) R.pts (bd4 H.pts) := by
    rw [hR,hH,P.std.boundary]
    exact hp.comp (O.on_seam P)
  let j := Emb.ofMap R H (Partner.emb_target d.toIsEmb edge_subset)
  have bj := Partner.iso_through_boundary (P.std.seamIso hH) j d
  have eq : EqOn (a.comp j).f (O.i.comp l).f R.pts := by
    intro x hx
    change a.f (p (O.i.f x)) = O.i.f (l.f x)
    rw [ha,hl,id_eq]
    exact hr ((O.on_seam P).maps (hR.le hx))
  obtain ⟨g,hg⟩ := ((a.comp j).induced.congr eq).conjugate (O.i.comp l).induced
  let z := e.trans (j.equiv bj).symm
  have hj : j.π (z zGen) = e zGen := (j.equiv bj).apply_symm_apply (e zGen)
  refine ⟨z,g,?_⟩
  rw [← Emb.comp_apply,hg,Emb.comp_apply,hj,he]

theorem seam_injective (P : AxisInputs) (hw : w ≠ 1) {R : Body 3}
    (hR : R.pts = bd4 K.ext.pts) (l : Emb R O.B) (hl : l.f = id) :
    Injective l.π := by
  obtain ⟨z,g,hg⟩ := O.read_axis P hR l hl
  apply cyclic_injective_free l.π z (S.b.trans (O.i.equiv O.iso).symm)
  intro he
  rw [he,map_one] at hg
  have hw' : S.b w = 1 := (MulAut.conj g).injective (hg.symm.trans (map_one _).symm)
  exact hw (S.b.injective (hw'.trans (map_one S.b).symm))

end Outside
end Brunnian.Satellite
