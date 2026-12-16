module

public import Brunnian.Relative.Placement
public import Brunnian.Satellite.TopMap

/-! # Cutting the satellite along the fixed equator -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} {Δ : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {c : StandardChart Δ} {S : Satellite K w U D} {g : V → V}

def retained (u : V → V) := plus \ u '' int4 handle
def upper (D : LinkData ι) (i : ι) := D.L i ∩ plus

theorem upper_sub (D : LinkData ι) (i : ι) : upper D i ⊆ plus := inter_subset_right

namespace InFront

variable (h : InFront c S)
include h

theorem lower_out : minus ⊆ sphere 4 \ S.t '' int4 handle :=
  fun _ hx => ⟨hx.1, fun p => (h.north (image_mono inside_subset p)).2 hx⟩

theorem lower_fixed : EqOn S.f id minus := by
  obtain ⟨_,_,hs,he⟩ := h.fixed
  exact fun _ hx => he ⟨hx.1,hs hx⟩

theorem upper_placement : Placement (retained S.t) S.f := by
  have hd : retained S.t ⊆ sphere 4 \ S.t '' int4 handle :=
    fun _ hx => ⟨plus_sub hx.1,hx.2⟩
  have fix {x : V} (hx : x ∈ retained S.t) (hm : S.f x ∈ minus) : S.f x = x :=
    S.to_sphere.inj (h.lower_out hm) (hd hx) (h.lower_fixed hm)
  have maps : MapsTo S.f (retained S.t) plus := by
    intro x hx
    rcases union.ge (S.to_sphere.maps (hd hx)) with hp | hm
    · exact hp
    · rw [fix hx hm]; exact hx.1
  obtain ⟨W,ho,hs,he⟩ := h.fixed
  refine ⟨S.to_sphere.restrict hd maps, ?_, W, ho,
    fun _ hx => hs hx.2, he.mono (inter_subset_inter (hd.trans sdiff_subset) Subset.rfl)⟩
  intro x hx
  constructor
  · intro hy
    rwa [fix hx hy.2] at hy
  · intro hy
    rwa [h.lower_fixed hy.2]

theorem front_sub (face : bd4 cap = seam) (i : ι) : front (c.t i) ⊆ retained S.t := by
  intro x hx
  have hs : x ∈ U.L i := by rw [h.source]; exact hx.1
  exact ⟨hx.2, (S.pattern_sub face i (image_mono belt_subset_cap hs)).2⟩

theorem split (i : ι) : D.L i = S.f '' front (c.t i) ∪ back (c.t i) := by
  rw [← S.component, h.source]
  change S.f '' slice (c.t i) = _
  rw [← slice_split, image_union, image_congr (h.lower_fixed.mono
    (show back (c.t i) ⊆ minus from inter_subset_right)), image_id]

theorem front_image (face : bd4 cap = seam) (i : ι) :
    S.f '' front (c.t i) = upper D i := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨(h.split i).ge (Or.inl hx), h.upper_placement.emb.maps.image_subset
      (image_mono (h.front_sub face i) hx)⟩
  · rintro x ⟨hD,hp⟩
    rcases (h.split i).le hD with h' | hb
    · exact h'
    · exact ⟨x, ⟨hb.1,hp⟩, h.lower_fixed hb.2⟩

theorem positive (face : bd4 cap = seam) : PositiveDisks (upper D) := by
  have he : displayed S.f (fun i => front (c.t i)) = upper D := funext (h.front_image face)
  rw [← he]
  exact h.upper_placement.disks c.positive (h.front_sub face)

theorem trace (face : bd4 cap = seam) (i : ι) :
    upper D i ∩ equator = front (c.t i) ∩ equator := by
  rw [← h.front_image face]
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hm⟩
    have he := (h.upper_placement.face _ (h.front_sub face i hy)).mp hm
    rw [h.lower_fixed he.2]
    exact ⟨hy,he⟩
  · rintro ⟨hx,he⟩
    exact ⟨⟨x,hx,h.lower_fixed he.2⟩,he⟩

theorem matches_fix (m : S.Matches g) : EqOn g id minus :=
  fun _ hx => (m.outside (h.lower_out hx)).trans (h.lower_fixed hx)

theorem matches_upper (m : S.Matches g) : TopIso g plus plus := by
  have he : g '' minus = minus := (image_congr (h.matches_fix m)).trans (image_id _)
  have eq := (m.top.sdiff minus_sub he).image
  apply m.top.restrict plus_sub
  have split : plus = (sphere 4 \ minus) ∪ equator := by
    ext x
    constructor
    · intro hx
      by_cases hy : x ∈ minus
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inl ⟨hx.1,hy⟩
    · rintro (hx | hx)
      · exact (union.ge hx.1).resolve_right hx.2
      · exact hx.1
  rw [split,image_union,eq,image_congr ((h.matches_fix m).mono
    (show equator ⊆ minus from inter_subset_right)),image_id]

theorem matches_front (face : bd4 cap = seam) (m : S.Matches g) (i : ι) :
    g '' front (c.t i) = upper D i := by
  rw [← h.front_image face]
  have hs : retained S.t ⊆ sphere 4 \ S.t '' int4 handle :=
    fun _ hx => ⟨plus_sub hx.1,hx.2⟩
  exact image_congr (m.outside.mono ((h.front_sub face i).trans hs))

end InFront
end Brunnian.Relative

