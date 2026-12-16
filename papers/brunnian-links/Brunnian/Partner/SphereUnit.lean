module

public import Brunnian.Partner.Models
public import Brunnian.Units.Meridian
public import Brunnian.Units.SphereUnit
public import Brunnian.Geometry.SmallBall

/-!
# The sphere summand and parametrized punctures

The unit diagram uses a coordinate ball in the first summand together
with a fixed pair of hemispheres. Transport to an arbitrary puncture
of a manifold diffeomorphic to the sphere uses disk homogeneity.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits

theorem standard_sphere_unit (X : Four) (c : X.Closed) :
    ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ IsSum X.pts S.pts X.pts := by
  obtain ⟨S,hS,cS⟩ := sphere_body (n := 4) (by decide) (by decide)
  refine ⟨S,hS,cS,?_⟩
  rw [hS]
  have ne : (univ ∩ int4 X.pts).Nonempty := ⟨X.base,mem_univ _,
    (Body.int_eq_of_closed c).ge X.base.property⟩
  obtain ⟨a,ha⟩ := small_ball isOpen_univ ne
  rw [univ_inter] at ha
  have h₁ : (1:ℝ)^2 = 1 := by norm_num
  have h₂ : (-1:ℝ)^2 = 1 := by norm_num
  have b : IsDiff (Stereo.ball (-1)) (disk 4)
      (sphere 4 \ Stereo.ball 1 '' int4 (disk 4)) := by
    rw [Stereo.opposite standard_round_inputs h₁]
    exact Stereo.ball_diff h₂
  obtain ⟨g,hg,lg,rg⟩ := b.inverse_exists
  refine ⟨⟨a,Stereo.ball 1,id,a ∘ g,?_,?_,.incl sdiff_subset,
    ha.comp hg.toIsEmb,?_,?_⟩⟩
  · rw [Basis.closed_int c]; exact ha
  · rw [sphere4_interior]; exact Stereo.ball_emb h₁
  · rw [image_id,image_comp,hg.image]
    exact Subset.antisymm (union_subset sdiff_subset ha.maps.image_subset) (fun x hx => by
      by_cases h : x ∈ a '' int4 (disk 4)
      · exact Or.inr (image_mono inside_subset h)
      · exact Or.inl ⟨hx,h⟩)
  · intro x hx y hy
    constructor
    · intro e
      have hh : g y ∈ bd4 (disk 4) := ⟨hg.maps hy,fun h => hx.2 ⟨g y,h,e.symm⟩⟩
      have hs := standard_shapes.diskFace.le hh
      exact ⟨g y,hs,e.symm,(Stereo.ball_eq 1 (-1) hs).trans (rg hy)⟩
    · rintro ⟨p,hp,rfl,rfl⟩
      rw [id_eq,comp_apply,Stereo.ball_eq 1 (-1) hp,lg (standard_shapes.diskFace.ge hp).1]

theorem standard_puncture (m : SphereDisks) : Basis.SpherePuncture := by
  rintro X ⟨f,hf⟩ a ha
  have h := hf.toIsEmb.comp (Basis.into_region ha)
  obtain ⟨c,hc,fit⟩ := other_ball standard_round_inputs m h
  obtain ⟨g,hg,lg,_⟩ := hf.inverse_exists
  have e : g '' ((f ∘ a) '' int4 (disk 4)) = a '' int4 (disk 4) := by
    rw [← image_comp]
    exact image_congr fun _ hx => lg ((Basis.into_region ha).maps hx.1)
  have k := hg.sdiff ((image_mono inside_subset).trans h.maps.image_subset) e
  refine ⟨_,k.comp hc,fun x hx => ?_⟩
  rw [comp_apply,fit hx]
  exact lg ((Basis.into_region ha).maps (standard_shapes.diskFace.ge hx).1)

end Brunnian
