module

public import Brunnian.Links.SmoothEnds
public import Brunnian.Links.Comparison
public import Brunnian.Units.Collar

/-! # Interior of a drilled exterior versus the literal open complement

The contraction in the normal coordinates replaces the closed tubes by
smaller closed tubes. Simultaneous uniqueness identifies the two choices.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits Radial

namespace Ends
variable {ι : Type} [Finite ι] {u : ι → V → V} {X : Four}

theorem absorption (P : TubeUniqueness) (t : Tubes cap X.pts u) :
    Diffeomorphic (int4 X.pts \ solids belt u) (int4 X.pts \ solids cap u) := by
  let r := shrink (push 0)
  have hr : IsEmb r cap cap := emb push_zero push_start.le
  have c : r '' belt = belt := by
    rw [show r '' belt = id '' belt from image_congr (fun _ h => belt_fixed _ h),image_id]
  have t' : Tubes cap X.pts (fun i => u i ∘ r) := by
    refine ⟨fun i => (t.emb i).comp hr,?_⟩
    intro i j hij
    rw [image_comp,image_comp]
    exact (t.disjoint hij).mono (image_mono hr.maps.image_subset)
      (image_mono hr.maps.image_subset)
  obtain ⟨g,d,_,e⟩ := P t t' (fun i => by rw [image_comp,c])
  have q : g '' solids cap u = solids (r '' cap) u := by
    rw [solids,image_iUnion]
    exact iUnion_congr fun i => (e i).trans (image_comp _ _ _)
  have a : solids cap u ⊆ int4 X.pts := iUnion_subset (fun i => (t.emb i).maps.image_subset)
  exact Diffeomorphic.trans ⟨_,change_diff t X.manifold inside_subset a⟩
    (Diffeomorphic.symm ⟨_,(d.on_inside 4).sdiff a q⟩)

theorem interior (P : TubeUniqueness) (c : X.Closed) (t : Tubes cap X.pts u) :
    Diffeomorphic (int4 (drill cap X.pts u)) (X.pts \ ⋃ i, u i '' belt) := by
  have e := (absorption P t).symm
  rw [show int4 X.pts = X.pts from Body.int_eq_of_closed c] at e
  rw [(t.exterior X.manifold manifold_cap compact_cap).2.1,
    show int4 X.pts = X.pts from Body.int_eq_of_closed c]
  exact e

end Ends

theorem standard_absorb (P : TubeUniqueness) : AbsorbOpenTube := by
  intro X u hu
  have t : Tubes cap X.pts (fun _ : Unit => u) :=
    ⟨fun _ => hu,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  simpa only [solids,iUnion_const] using Ends.absorption P t

end Brunnian
