module

public import Brunnian.Cyclic.Definition
public import Brunnian.Partner.Basic

/-!
# Moving the surgery to another representative

We first align the two solid tubes, including their core *images*. We then
compute the change of framing by comparing the full parametrizations.
No equality of the given framings is assumed.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- Relative general position for curves, isotopy extension, and tubular
neighborhood uniqueness. The last equality aligns core images, without any
hypothesis on the two normal framings. -/
structure MotionInputs : Prop where
  core : sphere 1 ⊆ handle
  face : seam ⊆ handle
  boundary : seam ⊆ bd4 handle
  move : ∀ {X : Four} {u t : V → V} {x : X.π},
    IsEmb u handle (int4 X.pts) → IsEmb t handle (int4 X.pts) →
    Represents X u x → Represents X t x →
    ∃ g, IsDiff g X.pts X.pts ∧ g '' (u '' handle) = t '' handle ∧
      g '' (u '' sphere 1) = t '' sphere 1

variable {X Y : Four} {u t v p r : V → V} {x : X.π}

theorem Represents.reframe (h : Represents X u x) (hr : IsDiff r (sphere 1) (sphere 1)) :
    Represents X (u ∘ r) x := by
  obtain ⟨C,i,e,hC,rfl,rfl⟩ := h
  have hh : IsDiff r C.pts C.pts := by rw [hC]; exact hr
  let b := Emb.ofMap C C hh.toIsEmb
  let a := b.equiv (b.bijective hh)
  refine ⟨C,i.comp b,e.trans a.symm,hC,rfl,?_⟩
  exact congrArg i.π (a.apply_symm_apply (e zGen))

theorem Represents.conj (h : Represents X u x) (w : X.π) :
    Represents X u (w * x * w⁻¹) := by
  obtain ⟨C,i,e,hC,rfl,rfl⟩ := h
  exact ⟨C, ⟨i.f, _, i.emb, i.induced.conj w⟩, e, hC, rfl, rfl⟩

theorem Represents.inv (h : Represents X u x) : Represents X u x⁻¹ := by
  obtain ⟨C,i,e,hC,rfl,rfl⟩ := h
  refine ⟨C,i,(MulEquiv.inv Zed).trans e,hC,rfl,?_⟩
  change i.π (e zGen⁻¹) = _
  rw [map_inv, map_inv]

theorem realize_one (R : RealizeCircles) (o : Orientable X.pts) (x : X.π) :
    ∃ u, IsEmb u handle (int4 X.pts) ∧ Represents X u x := by
  obtain ⟨u,h,hr⟩ := R X o (fun _ : Unit => x)
  exact ⟨u (), h.emb (), hr ()⟩

/-- The automorphism of the solid tube that makes two coordinate systems
agree after a prescribed ambient motion. -/
theorem compare_frames (F : MotionInputs) (hu : IsEmb u handle (int4 X.pts))
    (ht : IsEmb t handle (int4 X.pts)) (hx : Represents X u x) (hy : Represents X t x) :
    ∃ (g r : V → V), IsDiff g X.pts X.pts ∧ IsDiff r handle handle ∧
      IsDiff r (sphere 1) (sphere 1) ∧ EqOn (g ∘ (u ∘ r)) t handle := by
  obtain ⟨g,hg,ha,hb⟩ := F.move hu ht hx hy
  have he : IsDiff (g ∘ u) handle (t '' handle) := by
    apply (hg.toIsEmb.comp (Partner.emb_region hu)).on_image Subset.rfl
    exact (image_image g u handle).symm.trans ha
  obtain ⟨k,hk,_,hr⟩ := he.inverse_exists
  have htk : IsDiff (k ∘ t) handle handle := hk.comp ht.onto_image
  have hEq : EqOn (g ∘ (u ∘ (k ∘ t))) t handle := fun z hz => hr ⟨z,hz,rfl⟩
  refine ⟨g,k ∘ t,hg,htk,htk.toIsEmb.on_image F.core ?_, hEq⟩
  apply (he.inj.image_eq_image_iff ((image_mono F.core).trans htk.maps.image_subset) F.core).mp
  rw [image_image (g ∘ u)]
  rw [image_image] at hb
  exact (image_congr (hEq.mono F.core)).trans hb.symm

/-- A full framed surgery can be moved onto any given representative by
altering its framing. The result of surgery stays exactly the same. -/
theorem move_surgery (F : MotionInputs) (hu : IsEmb u handle (int4 X.pts))
    (hx : Represents X u x) (hy : Represents X t x) (s : Surgery X.pts Y.pts t v p) :
    ∃ r p', IsDiff r handle handle ∧ IsDiff r (sphere 1) (sphere 1) ∧
      Surgery X.pts Y.pts (u ∘ r) v p' := by
  obtain ⟨g,r,hg,hr,hc,he⟩ := compare_frames F hu s.emb hx hy
  have hnew : IsEmb (u ∘ r) handle (int4 X.pts) := hu.comp hr.toIsEmb
  have hi : g '' ((u ∘ r) '' int4 handle) = t '' int4 handle := by
    rw [image_image]
    exact image_congr (he.mono inside_subset)
  have hg' := hg.sdiff ((image_mono inside_subset).trans (Partner.emb_region hnew).maps.image_subset) hi
  refine ⟨r,p ∘ g,hr,hc,⟨fun _ => hnew, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,
    CircleSurgery.new s, ?_, ?_⟩
  · simpa only [drill_single] using s.outside.comp hg'
  · intro i z hz
    exact (congrArg p (he (F.face hz))).trans (CircleSurgery.seamEq s i z hz)

theorem CanOperate.at_tube (F : MotionInputs) (h : CanOperate X x)
    (hu : IsEmb u handle (int4 X.pts)) (hx : Represents X u x) :
    ∃ (Y : Four) (r v p : V → V), IsDiff r handle handle ∧ IsDiff r (sphere 1) (sphere 1) ∧
      Surgery X.pts Y.pts (u ∘ r) v p ∧ FitsJ Y := by
  obtain ⟨Y,t,v,p,hy,s,hY⟩ := h
  obtain ⟨r,p',hr,hc,hs⟩ := move_surgery F hu hx hy s
  exact ⟨Y,r,v,p',hr,hc,hs,hY⟩

end Brunnian
