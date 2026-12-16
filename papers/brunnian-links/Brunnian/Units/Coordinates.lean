module

public import Brunnian.Units.Unknot
public import Brunnian.Links.Tubes

/-!
# From an arbitrary smooth sphere embedding to normal coordinates

The tubular-neighborhood theorem initially identifies the zero section
only as a subset. Extend the actual discrepancy of parametrizations over
the product tube by the identity in the normal direction. This supplies
the required orientation of the knot without any orientation assumption
on the original choice of tube.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner
open scoped ContDiff

namespace ProductLift

def base (x : V) := Round.scale 0 1 x
def normal (x : V) := Round.scale 1 0 x
def lift (f : V → V) (x : V) := normal x + f (base x)

theorem split (x : V) : normal x + base x = x := by
  funext j
  simp [base,normal,Round.scale]
  split_ifs <;> ring

theorem base_on {x : V} (hx : x ∈ belt) : base x = x := by
  funext j
  by_cases h : j.val < 2
  · have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl|rfl
    · simp [base,Round.scale,hx.2.1]
    · simp [base,Round.scale,hx.2.2]
  · simp [base,Round.scale,h]

theorem normal_on {x : V} (hx : x ∈ belt) : normal x = 0 := by
  have h := split x
  rw [base_on hx] at h
  exact add_right_cancel (h.trans (zero_add x).symm)

theorem base_maps : MapsTo base cap belt := by
  intro x hx
  refine ⟨⟨Round.scale_plane _ _ hx.1,?_,?_⟩,?_,?_⟩
  · change Round.u (Round.scale 0 1 x) ≤ 1
    rw [Round.scale_u]; norm_num
  · change Round.v (Round.scale 0 1 x) = 1
    rw [Round.scale_v,show Round.v x = 1 from hx.2.2]; norm_num
  · change (0:ℝ)*x 0 = 0; ring
  · change (0:ℝ)*x 1 = 0; ring

theorem lift_on (f : V → V) {x : V} (hx : x ∈ belt) : lift f x = f x := by
  rw [lift,normal_on hx,base_on hx,zero_add]

theorem normal_add (x y : V) (hy : y ∈ belt) : normal (normal x + y) = normal x := by
  have e : normal (normal x + y) = normal x + normal y := by
    funext j
    simp only [normal,Round.scale,Pi.add_apply]
    split_ifs <;> ring
  rw [e,normal_on hy,add_zero]

theorem base_add (x y : V) (hy : y ∈ belt) : base (normal x + y) = y := by
  have e := split (normal x + y)
  rw [normal_add x y hy] at e
  exact add_left_cancel e

theorem maps {f : V → V} (h : MapsTo f belt belt) : MapsTo (lift f) cap cap := by
  intro x hx
  have hy := h (base_maps hx)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simp [lift,normal,Round.scale,hx.1 j hj,hy.1.1 j hj]
  · have e := hx.2.1
    rw [squareSum02] at e ⊢
    simpa [lift,normal,Round.scale,hy.2.1,hy.2.2] using e
  · have e := hy.1.2.2
    rw [squareSum25] at e ⊢
    simpa [lift,normal,Round.scale] using e

theorem smooth_add {f g : V → V} {S : Region} (hf : SmoothOn f S) (hg : SmoothOn g S) :
    SmoothOn (fun x => f x + g x) S := by
  intro x hx
  obtain ⟨U,hu,xu,a,ha,ea⟩ := hf _ hx
  obtain ⟨W,hw,xw,b,hb,eb⟩ := hg _ hx
  exact ⟨U ∩ W,hu.inter hw,⟨xu,xw⟩,fun y => a y + b y,
    (ha.mono inter_subset_left).add (hb.mono inter_subset_right),
    fun _ hy => congrArg₂ (· + ·) (ea ⟨hy.1,hy.2.1⟩) (eb ⟨hy.1,hy.2.2⟩)⟩

theorem smooth {f : V → V} (h : SmoothOn f belt) : SmoothOn (lift f) cap := by
  have scale (p q : ℝ) : SmoothOn (Round.scale p q) cap :=
    Round.smooth_scale (.of_contDiff contDiff_const) (.of_contDiff contDiff_const)
  exact smooth_add (scale 1 0) (h.comp (scale 0 1) base_maps)

theorem inverse {f g : V → V} (h : MapsTo f belt belt) (e : LeftInvOn g f belt) :
    LeftInvOn (lift g) (lift f) cap := by
  intro x hx
  have hy := h (base_maps hx)
  rw [lift,lift,normal_add _ _ hy,base_add _ _ hy,e (base_maps hx),split]

theorem diffeo {f : V → V} (h : IsDiff f belt belt) : IsDiff (lift f) cap cap := by
  obtain ⟨g,hg,hl,hr⟩ := h.inverse_exists
  exact ⟨⟨maps h.maps,smooth h.smooth,lift g,inverse h.maps hl,
    (smooth hg.smooth).mono (maps h.maps).image_subset⟩,
    fun y hy => ⟨lift g y,maps hg.maps hy,inverse hg.maps hr hy⟩⟩

end ProductLift

variable {X : Four} {e : V → V}

theorem tube_of_system (l : LinkInputs) (r : RoundInputs) (hx : X.pts = sphere 4)
    {J : Region} (hs : SphereSystem (fun _ : Unit => J) (sphere 4)) :
    ∃ K : Tubed X, K.knot = J := by
  obtain ⟨u,hu,he⟩ := l.tubular hs
  have ht : Tubes cap X.pts (fun _ : Unit => u ()) := by rw [hx]; exact hu
  obtain ⟨A,_,ha,_,ca,bd⟩ := l.cut (r.closed hx) ht
  rw [drill_single] at ha
  simp only [iUnion_const] at bd
  exact ⟨⟨u (),emb_region (ht.emb ()),A,ha,ca,bd⟩,he ()⟩

/-- Every smooth embedding, including its parametrization of S², occurs
as the restriction of a marked product tube with a compact exterior. -/
theorem tube_of_embedding (l : LinkInputs) (r : RoundInputs) (hx : X.pts = sphere 4)
    (he : IsEmb e (sphere 2) (sphere 4)) :
    ∃ K : Tubed X, EqOn (K.tube ∘ Stereo.span) e (sphere 2) := by
  have hs : SphereSystem (fun _ : Unit => e '' sphere 2) (sphere 4) :=
    ⟨fun _ => he.maps.image_subset,fun _ => ⟨_,he.onto_image⟩,
      fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨K,ek⟩ := tube_of_system l r hx hs
  have d := K.emb.on_image belt_subset_cap ek
  obtain ⟨b,hb,_,hr⟩ := d.inverse_exists
  have ds := Stereo.span_emb.on_image (sphere_disk_subset 2) Stereo.span_image
  obtain ⟨a,ha,hl,_⟩ := ds.inverse_exists
  let f := b ∘ e ∘ a
  have hf : IsDiff f belt belt := hb.comp (he.onto_image.comp ha)
  have g := ProductLift.diffeo hf
  let t := K.tube ∘ ProductLift.lift f
  have ext : K.ext.pts = X.pts \ t '' int4 cap := by
    have hi : ProductLift.lift f '' int4 cap = int4 cap := g.image_inside 4
    unfold t
    rw [K.extPts,image_comp,hi]
  have bd : bd4 K.ext.pts = t '' seam := by
    have h : ProductLift.lift f '' seam = seam := by
      rw [← r.capFace]
      exact g.image_edge 4
    unfold t
    rw [K.boundary,image_comp,h]
  refine ⟨⟨t,K.emb.comp g.toIsEmb,K.ext,ext,K.compact,bd⟩,?_⟩
  intro x hx'
  change K.tube (ProductLift.lift f (Stereo.span x)) = e x
  rw [ProductLift.lift_on _ (ds.maps hx')]
  change K.tube (b (e (a (Stereo.span x)))) = _
  rw [hl hx',hr (he.onto_image.maps hx')]

theorem knot_of_coordinates {K : Tubed X} (h : EqOn (K.tube ∘ Stereo.span) e (sphere 2)) :
    K.knot = e '' sphere 2 := by
  rw [← image_congr h,image_comp,Stereo.span_image]
  rfl

end Brunnian.KnotUnits
