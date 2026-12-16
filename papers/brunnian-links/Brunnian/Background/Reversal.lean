module

public import Brunnian.Background.LoopClass
public import Brunnian.Cyclic.Meridians

/-!
# Choosing the sign of a parametrized core

The reflection on the second coordinate reverses the generator of the
fundamental group, as can be seen on the whole generator path.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace CircleMap
open unitInterval Bing Real KnotUnits KnotUnits.Stereo

def reverse (x : V) : V := pt (x 0) (-x 1) 0 0 0

theorem reverse_tour (t : I) : reverse (tour t).val = (tour.symm t).val := by
  change _ = (tour (unitInterval.symm t)).val
  rw [tour_eq,tour_eq,unitInterval.coe_symm_eq,sub_mul,one_mul,AddCircle.coe_sub,
    AddCircle.coe_period,zero_sub,neg_neg,← AddCircle.coe_neg,polar_coe,polar_coe]
  change pt (cos (-(t.val * period))) (-(sin (-(t.val * period)))) 0 0 0 = _
  rw [Real.cos_neg,Real.sin_neg,neg_neg]
  rfl

theorem reverse_diff : IsDiff reverse (sphere 1) (sphere 1) := by
  have h : MapsTo reverse (sphere 1) (sphere 1) := by
    intro x hx
    obtain ⟨t,e⟩ := tour_surj ⟨x,hx⟩
    change reverse (Subtype.val (⟨x,hx⟩ : S)) ∈ _
    rw [← e,reverse_tour]
    exact (tour.symm t).property
  have s (A : Region) : SmoothOn reverse A := by
    apply SmoothOn.of_contDiff
    unfold reverse
    apply smooth_code <;> fun_prop
  have e (x : V) (hx : x ∈ sphere 1) : reverse (reverse x) = x := by
    change pt (x 0) (- -x 1) 0 0 0 = x
    rw [neg_neg]
    exact unpack2 hx.1
  exact ⟨⟨h,s _,reverse,fun x hx => e x hx,s _⟩,fun x hx => ⟨_,h hx,e x hx⟩⟩

theorem reverse_induced :
    ∃ p : model.π →* model.π, Induces model model reverse p ∧
      p (element tour) = (element tour)⁻¹ := by
  exact induce_tour (Y := model) reverse_diff.map (fun _ => rfl) tour.symm
    (fun t => Subtype.ext (reverse_tour t))

end CircleMap

open CircleMap

theorem Represents.orient {X : Four} {f : V → V} {x : X.π}
    (h : Represents X f x) :
    ∃ r, IsDiff r (sphere 1) (sphere 1) ∧ Based X (f ∘ r) x := by
  obtain ⟨C,i,e,hC,rfl,rfl⟩ := h
  let j := Emb.incl model C (show sphere 1 ⊆ C.pts from hC.ge)
  have b : Bijective j.π :=
    j.bijective (show IsDiff id (sphere 1) C.pts by rw [hC]; exact .id _)
  obtain ⟨u,hu⟩ := generator
  have a := cyclic_sign e (u.trans (j.equiv b))
  change e zGen = j.π (u zGen) ∨ e zGen = (j.π (u zGen))⁻¹ at a
  rw [hu] at a
  rcases a with a|a
  · exact ⟨id,.id _,_,i.induced.comp j.induced,congrArg i.π a.symm⟩
  · obtain ⟨p,hp,ep⟩ := reverse_induced
    refine ⟨CircleMap.reverse,reverse_diff,_,i.induced.comp (j.induced.comp hp),?_⟩
    change i.π (j.π (p (element tour))) = i.π (e zGen)
    rw [ep,a]
    exact congrArg i.π (map_inv j.π (element tour))

end Brunnian
