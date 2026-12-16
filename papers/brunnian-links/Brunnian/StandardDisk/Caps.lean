module

public import Brunnian.StandardDisk.Double
public import Brunnian.StandardSphere.Link

/-!
# Capping by a prescribed second disk link

A single chart of the double is used for every component. The actual
subset of the round sphere is the image of the corresponding subset
of the quotient.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function
open Appendix (E S)
open StandardSphere (pad trim pad_embedding pad_boundary pad_disk)

variable {m : ℕ}

/-- The union inside the quotient of the two closed balls. -/
def capped (U L : Link m) (i : Fin m) : Set Double :=
  upperCopy '' L.component i ∪ lowerCopy '' U.component i

namespace DoubleChart

def capWith (c : DoubleChart) (U L : Link m) (i : Fin m) : Set (S 4) :=
  c.northMap '' L.component i ∪ c.southMap '' U.component i

theorem capped_image (c : DoubleChart) (U L : Link m) (i : Fin m) :
    c.homeo '' capped U L i = c.capWith U L i := by
  rw [capped,image_union,← image_comp,← image_comp]
  rfl

theorem seam (c : DoubleChart) (U L : Link m) (i : Fin m) (e : L.boundary i = U.boundary i) :
    c.northMap '' L.component i ∩ c.southMap '' U.component i =
      c.northMap '' L.boundary i := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,_,a⟩⟩
    exact ⟨x,⟨hx,((c.meet x y).mp a.symm).2⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_image_of_mem _ hx.1,x,(e.le hx).1,(c.same_map hx.2).symm⟩

theorem halves_smooth (c : DoubleChart) :
    ∃ e : plus ≃ₜ minus, LocallySmooth (Subtype.val ∘ e) ∧
      LocallySmooth (Subtype.val ∘ e.symm) ∧
      ∀ x : plus, x.val ∈ equator → (e x).val = x.val := by
  obtain ⟨a,ha,sa,ia⟩ := c.north_homeo
  obtain ⟨b,hb,sb,ib⟩ := c.south_homeo
  have comp {X Y : Set (E 5)} (f : X → B 4) (g : B 4 → Y)
      (hf : LocallySmooth (Subtype.val ∘ f)) (hg : LocallySmooth (Subtype.val ∘ g)) :
      LocallySmooth (Subtype.val ∘ g ∘ f) := by
    let u := extend Subtype.val (Subtype.val ∘ f) (fun _ => 0)
    let v := extend Subtype.val (Subtype.val ∘ g) (fun _ => 0)
    have eu (x : X) : u x.val = (f x).val := Subtype.val_injective.extend_apply _ _ x
    have ev (y : B 4) : v y.val = (g y).val := Subtype.val_injective.extend_apply _ _ y
    have t : MapsTo u X (closed 4) := fun x hx => (eu ⟨x,hx⟩).symm ▸ (f ⟨x,hx⟩).property
    have eq (x : X) : (v ∘ u) x.val = (g (f x)).val := by rw [comp_apply,eu,ev]
    exact (local_iff eq).mpr (((local_iff ev).mp hg).comp ((local_iff eu).mp hf) t)
  refine ⟨a.symm.trans b,comp a.symm b ia sb,comp b.symm a ib sa,?_⟩
  intro x hx
  have ex := (ha (a.symm x)).trans (congrArg Subtype.val (a.apply_symm_apply x))
  have hy : (a.symm x).val ∈ Metric.sphere 0 1 :=
    (c.northDiff.inj.mem_image_iff Metric.sphere_subset_closedBall (a.symm x).property).mp
      (c.north_face.ge (ex.symm ▸ hx))
  exact (hb _).symm.trans ((c.same hy).symm.trans ex)

variable (c : Relative.DoubleChart)

theorem north_chart :
    IsDiff c.north (pad 4 '' closed 4) (pad 5 '' plus) := by
  rw [closed,pad_disk (by decide : 4 ≤ 10),plus_image]
  exact c.northDiff

theorem south_chart :
    IsDiff c.south (pad 4 '' closed 4) (pad 5 '' minus) := by
  rw [closed,pad_disk (by decide : 4 ≤ 10),minus_image]
  exact c.southDiff

def ofRelative : DoubleChart where
  north := trim (by decide : 5 ≤ 10) ∘ c.north ∘ pad 4
  south := trim (by decide : 5 ≤ 10) ∘ c.south ∘ pad 4
  northDiff := ((Represents.recover (by decide) (north_chart c).maps).diff_iff
    (by decide) (by decide)).mp (north_chart c)
  southDiff := ((Represents.recover (by decide) (south_chart c).maps).diff_iff
    (by decide) (by decide)).mp (south_chart c)
  same := fun _ hx => congrArg (trim (by decide : 5 ≤ 10))
    (c.same ((pad_boundary (by decide : 3 < 10)).le (mem_image_of_mem _ hx)))

theorem cap_image (U L : Link m) (i : Fin m) :
    StandardSphere.point '' (ofRelative c).capWith U L i =
      c.capWith U.coordinates L.coordinates i := by
  have hn (x : B 4) : StandardSphere.point ((ofRelative c).northMap x) = c.north (point x) :=
    (Represents.recover (by decide) (north_chart c).maps _ x.property).symm
  have hs (x : B 4) : StandardSphere.point ((ofRelative c).southMap x) = c.south (point x) :=
    (Represents.recover (by decide) (south_chart c).maps _ x.property).symm
  rw [capWith,image_union,← image_comp,← image_comp,
    show StandardSphere.point ∘ (ofRelative c).northMap = c.north ∘ point from funext hn,
    show StandardSphere.point ∘ (ofRelative c).southMap = c.south ∘ point from funext hs,
    image_comp,image_comp]
  rfl

theorem cap_eq (U L : Link m) (K : Appendix.Link 2 m)
    (e : c.capWith U.coordinates L.coordinates = K.coordinates) :
    (ofRelative c).capWith U L = K.component := by
  funext i
  apply (StandardSphere.point_inj (by decide : 4 < 10)).image_injective
  exact (cap_image c U L i).trans (congrFun e i)

end DoubleChart
end Brunnian.StandardDisk
