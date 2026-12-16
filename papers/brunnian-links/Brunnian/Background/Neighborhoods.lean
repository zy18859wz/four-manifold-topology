module

public import Brunnian.Background.Disks
public import Brunnian.Units.Unknot

/-! # Neighborhood comparison in the connected-sum criterion -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

theorem standard_neighborhoods (D : Disks.Parametrized) (T : TubeUniqueness) :
    NeighborhoodMotion := by
  constructor
  · intro X c b d a e
    rw [← show int4 X.pts = X.pts from Body.int_eq_of_closed c] at a e
    obtain ⟨_,_,_,H,h⟩ := Disks.lower (X := X) D (by decide) (by decide)
      (Disks.system_one a) (Disks.system_one e)
    exact ⟨_,H.diff sdiff_subset,by rw [← image_comp]; exact image_congr (h ())⟩
  · intro X c f g a e w
    have tube {f : V → V} (a : IsEmb f cap X.pts) :
        Tubes cap X.pts (fun _ : Unit => f) := by
      refine ⟨fun _ => ?_,fun _ _ h => (h rfl).elim⟩
      rw [show int4 X.pts = X.pts from Body.int_eq_of_closed c]
      exact a
    obtain ⟨d,h,_,eq⟩ := T (tube a) (tube e) (fun _ => w)
    exact ⟨d,h,eq ()⟩

end Brunnian
