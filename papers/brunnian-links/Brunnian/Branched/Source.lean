module

public import Brunnian.Branched.HandleCover

/-!
# Normalizing a branched cover with arbitrary total manifold

The prescribed product chart and the ordinary cover off the branch locus
suffice. Fiber counts force the full inverse image of the solid tube and
identify the restriction to the compact exterior. The source manifold
can then be identified diffeomorphically with the standard four-sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

/-- A charted branched map with a closed connected source. No
diffeomorphism type of the source or of its exterior is assumed. -/
structure BranchedSource (M : Four) (u v q : V → V) (d : ℕ) : Prop where
  closed : M.Closed
  order : 2 ≤ d
  base : IsEmb u cap (int4 (sphere 4))
  lift : IsEmb v cap (int4 M.pts)
  smooth : SmoothOn q M.pts
  formula : ∀ z ∈ cap, q (v z) = u (normalPower d z)
  away : SmoothCoverOn d q (M.pts \ v '' belt) (sphere 4 \ u '' belt)

namespace Branched

variable {A B X Y R : Region} {p q u v f g : V → V} {d : ℕ}

/-- Saturation by an injective map of two covers of the same finite degree. -/
theorem saturated_square (h : SmoothCoverOn d q X Y) (hp : SmoothCoverOn d p A B)
    (hu : MapsTo u B Y) (hv : MapsTo v A X) (hi : InjOn v A)
    (he : EqOn (q ∘ v) (u ∘ p) A) (x : V) (hx : x ∈ X) (hx' : q x ∈ u '' B) :
    x ∈ v '' A := by
  obtain ⟨y,hy,hy'⟩ := hx'
  let F : FiberOn p A y → FiberOn q X (u y) := fun z =>
    ⟨⟨v z.val.val,hv z.val.property⟩,(he z.val.property).trans (congrArg u z.property)⟩
  have hinj : Injective F := by
    intro z w h
    exact Subtype.ext (Subtype.ext (hi z.val.property w.val.property
      (congrArg (fun t : FiberOn q X (u y) => t.val.val) h)))
  let : Finite (FiberOn p A y) := (hp.degree _ hy).1
  let : Finite (FiberOn q X (u y)) := (h.degree _ (hu hy)).1
  have hb := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨hinj,(hp.degree _ hy).2.trans (h.degree _ (hu hy)).2.symm⟩
  obtain ⟨z,hz⟩ := hb.2 ⟨⟨x,hx⟩,hy'.symm⟩
  exact ⟨_,z.val.property,congrArg (fun t : FiberOn q X (u y) => t.val.val) hz⟩

theorem embeds_off (hv : IsEmb v cap (int4 X)) :
    MapsTo v (cap \ belt) (X \ v '' belt) := by
  intro z hz
  refine ⟨inside_subset (hv.maps hz.1),?_⟩
  rintro ⟨w,hw,h⟩
  exact hz.2 (hv.inj hw.1 hz.1 h ▸ hw)

theorem sdiff_move (hv : IsEmb v cap (int4 X)) (hR : R ⊆ cap)
    (hf : IsDiff f X Y) (hg : IsDiff g Y X) (hgf : LeftInvOn g f X) :
    IsDiff g (Y \ (f ∘ v) '' R) (X \ v '' R) := by
  have h : v '' R ⊆ X := (image_mono hR).trans (Basis.into_region hv).maps.image_subset
  rw [image_comp]
  exact hg.sdiff ((image_mono h).trans hf.maps.image_subset) (by
    rw [image_image]
    exact (image_congr (show EqOn (fun x => g (f x)) id (v '' R)
      from fun _ hx => hgf (h hx))).trans (image_id _))

end Branched

namespace BranchedSource
open Branched
variable {M : Four} {u v q : V → V} {d : ℕ} (a : BranchedSource M u v q d)
include a

theorem maps : MapsTo q M.pts (sphere 4) := by
  intro x hx
  by_cases h : x ∈ v '' belt
  · obtain ⟨z,hz,rfl⟩ := h
    rw [a.formula z hz.1]
    exact inside_subset (a.base.maps ((power_cap (by have := a.order; omega : d ≠ 0)).mpr hz.1))
  exact (a.away.maps ⟨hx,h⟩).1

theorem full (x : V) (hx : x ∈ M.pts) : q x ∈ u '' cap ↔ x ∈ v '' cap := by
  constructor
  · rintro ⟨z,hz,he⟩
    by_cases h : x ∈ v '' belt
    · exact image_mono belt_subset_cap h
    have ht : z ∈ cap \ belt := ⟨hz,fun h' => (a.away.maps ⟨hx,h⟩).2 ⟨z,h',he⟩⟩
    exact image_mono sdiff_subset (saturated_square a.away (cap_cover complexSheets a.order)
      (embeds_off a.base) (embeds_off a.lift) (a.lift.inj.mono sdiff_subset)
      (fun z hz => a.formula z hz.1) x ⟨hx,h⟩ ⟨z,ht,he⟩)
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(power_cap (by have := a.order; omega : d ≠ 0)).mpr hz,(a.formula z hz).symm⟩

theorem exterior (S : Basis.Shapes) :
    SmoothCoverOn d q (M.pts \ v '' int4 cap) (sphere 4 \ u '' int4 cap) := by
  refine a.away.pullback (sdiff_subset_sdiff_right (image_mono S.beltInt))
    (sdiff_subset_sdiff_right (image_mono S.beltInt)) (fun x hx => ?_)
  have hm : q x ∈ sphere 4 := (a.away.maps hx).1
  have hn : d ≠ 0 := by have := a.order; omega
  have hs : MapsTo (normalPower d) cap cap := fun _ h => (power_cap hn).mpr h
  simp only [mem_sdiff,hm,hx.1,true_and,not_iff_not]
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := (a.full x hx.1).mp (image_mono inside_subset h)
    obtain ⟨w,hw,he⟩ := h
    have he' := a.base.inj (inside_subset hw) (hs hz) (he.trans (a.formula z hz))
    exact ⟨z,(power_int S.capFace hn hs hz).mp (he' ▸ hw),rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(power_int S.capFace hn hs (inside_subset hz)).mpr hz,
      (a.formula z (inside_subset hz)).symm⟩

theorem exterior_handle (H : Inputs) (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle) :
    Diffeomorphic (M.pts \ v '' int4 cap) handle := by
  obtain ⟨X,hX,_⟩ := cut_cap H.links a.closed a.lift
  obtain ⟨Y,_,hY,_⟩ := cut_tube H.links a.base
  have ht : SmoothCoverOn d q X.pts Y.pts := by rw [hX,hY]; exact a.exterior H.shapes
  obtain ⟨p,_,hp⟩ := ht.pointed
  rw [← hX]
  exact cover_diffeomorphic H.toSources p hp (hY.symm ▸ hE)

theorem sphere_source (H : Inputs) (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle) :
    Diffeomorphic M.pts (sphere 4) :=
  sphere_of_handle H a.closed a.lift (a.exterior_handle H hE)

/-- Transport through any specified identification of the source
manifold with the standard sphere. -/
theorem normalize_with (S : Basis.Shapes) {f g : V → V}
    (hf : IsDiff f M.pts (sphere 4)) (hg : IsDiff g (sphere 4) M.pts)
    (hgf : LeftInvOn g f M.pts) (hfg : LeftInvOn f g (sphere 4)) :
    CyclicBranched u (f ∘ v) (q ∘ g) d := by
  have hv := (hf.on_inside 4).toIsEmb.comp a.lift
  refine ⟨a.order,a.base,hv,a.maps.comp hg.maps,a.smooth.comp hg.smooth hg.maps,?_,?_,
    (a.exterior S).pre (sdiff_move a.lift inside_subset hf hg hgf),
    a.away.pre (sdiff_move a.lift belt_subset_cap hf hg hgf)⟩
  · intro z hz
    rw [comp_apply,comp_apply,hgf (inside_subset (a.lift.maps hz)),a.formula z hz]
  · intro x hx
    rw [comp_apply,a.full _ (hg.maps hx)]
    constructor
    · rintro ⟨z,hz,hz'⟩
      exact ⟨z,hz,(congrArg f hz').trans (hfg hx)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hgf (inside_subset (a.lift.maps hz))).symm⟩

theorem normalize (H : Inputs) (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle) :
    ∃ f g, IsDiff f M.pts (sphere 4) ∧ IsDiff g (sphere 4) M.pts ∧
      LeftInvOn g f M.pts ∧ LeftInvOn f g (sphere 4) ∧
      CyclicBranched u (f ∘ v) (q ∘ g) d := by
  obtain ⟨f,hf⟩ := a.sphere_source H hE
  obtain ⟨g,hg,hgf,hfg⟩ := hf.inverse_exists
  exact ⟨f,g,hf,hg,hgf,hfg,a.normalize_with H.shapes hf hg hgf hfg⟩

end BranchedSource
end Brunnian
