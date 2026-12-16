module

public import Brunnian.StandardDisk.Tubes

/-!
# Two smooth copies of the closed four-ball in the round sphere

The hemisphere charts are smooth with smooth inverse up to their
boundary. The charts agree pointwise on the whole three-sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open Appendix (E S)
open StandardSphere (pad trim pad_embedding pad_boundary pad_disk)

def plus := {x : E 5 | x ∈ Metric.sphere 0 1 ∧ 0 ≤ x 2}
def minus := {x : E 5 | x ∈ Metric.sphere 0 1 ∧ x 2 ≤ 0}
def equator := {x : E 5 | x ∈ Metric.sphere 0 1 ∧ x 2 = 0}

theorem halves_union : plus ∪ minus = Metric.sphere 0 1 := by
  ext x
  exact ⟨fun h => h.elim And.left And.left,fun h =>
    (le_total 0 (x 2)).imp (And.intro h) (And.intro h)⟩

theorem halves_inter : plus ∩ minus = equator := by
  ext x
  exact ⟨fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.ge⟩,h.1,h.2.le⟩⟩

theorem plus_image : pad 5 '' plus = Relative.plus := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    exact Relative.plus_iff.mpr
      ⟨(pad_boundary (by decide : 4 < 10)).le (mem_image_of_mem _ hx),h⟩
  · intro y hy
    obtain ⟨hw,h⟩ := Relative.plus_iff.mp hy
    obtain ⟨x,hx,rfl⟩ := (pad_boundary (by decide : 4 < 10)).ge hw
    exact ⟨x,⟨hx,h⟩,rfl⟩

theorem minus_image : pad 5 '' minus = Relative.minus := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    exact Relative.minus_iff.mpr
      ⟨(pad_boundary (by decide : 4 < 10)).le (mem_image_of_mem _ hx),h⟩
  · intro y hy
    obtain ⟨hw,h⟩ := Relative.minus_iff.mp hy
    obtain ⟨x,hx,rfl⟩ := (pad_boundary (by decide : 4 < 10)).ge hw
    exact ⟨x,⟨hx,h⟩,rfl⟩

theorem equator_image : pad 5 '' equator = Relative.equator := by
  rw [← halves_inter,image_inter (pad_embedding (by decide : 5 ≤ 10)).injective,
    plus_image,minus_image]
  rfl

structure DoubleChart where
  north : E 4 → E 5
  south : E 4 → E 5
  northDiff : DiffeomorphismOn north (closed 4) plus
  southDiff : DiffeomorphismOn south (closed 4) minus
  same : EqOn north south (Metric.sphere 0 1)

namespace DoubleChart
variable (c : DoubleChart)

theorem north_homeo :
    ∃ e : B 4 ≃ₜ plus, (∀ x : B 4, c.north x.val = (e x).val) ∧
      LocallySmooth (Subtype.val ∘ e) ∧ LocallySmooth (Subtype.val ∘ e.symm) :=
  c.northDiff.smoothHomeo (by decide) (by decide)

theorem south_homeo :
    ∃ e : B 4 ≃ₜ minus, (∀ x : B 4, c.south x.val = (e x).val) ∧
      LocallySmooth (Subtype.val ∘ e) ∧ LocallySmooth (Subtype.val ∘ e.symm) :=
  c.southDiff.smoothHomeo (by decide) (by decide)

theorem north_face : c.north '' Metric.sphere 0 1 = equator := by
  let h4 : 4 ≤ 10 := by decide
  let h5 : 5 ≤ 10 := by decide
  let a := pad 5 ∘ c.north ∘ trim h4
  have ha : IsDiff a (disk 4) Relative.plus := by
    rw [← plus_image,← pad_disk h4]
    exact ((Represents.canonical h4 _ _).diff_iff h4 h5).mpr c.northDiff
  apply (pad_embedding h5).injective.image_injective
  rw [equator_image,← (Represents.canonical h4 _ _).image,pad_boundary (by decide : 3 < 10)]
  exact face_of_chart ha

theorem south_face : c.south '' Metric.sphere 0 1 = equator :=
  (image_congr c.same.symm).trans c.north_face

def northMap (x : B 4) : S 4 := ⟨c.north x.val,(c.northDiff.maps x.property).1⟩
def southMap (x : B 4) : S 4 := ⟨c.south x.val,(c.southDiff.maps x.property).1⟩

theorem north_inj : Injective c.northMap := fun x y h =>
  Subtype.ext (c.northDiff.inj x.property y.property (congrArg Subtype.val h))

theorem south_inj : Injective c.southMap := fun x y h =>
  Subtype.ext (c.southDiff.inj x.property y.property (congrArg Subtype.val h))

theorem north_continuous : Continuous c.northMap :=
  c.northDiff.smooth.continuousOn.domRestrict.subtype_mk _

theorem south_continuous : Continuous c.southMap :=
  c.southDiff.smooth.continuousOn.domRestrict.subtype_mk _

theorem same_map : EqOn c.northMap c.southMap (face 4) :=
  fun _ hx => Subtype.ext (c.same hx)

theorem meet (x y : B 4) :
    c.northMap x = c.southMap y ↔ x = y ∧ x ∈ face 4 := by
  constructor
  · intro h
    have m : c.north x.val ∈ equator := by
      rw [← halves_inter]
      have p : c.north x.val = c.south y.val := congrArg Subtype.val h
      exact ⟨c.northDiff.maps x.property,p.symm ▸ c.southDiff.maps y.property⟩
    have hx : x ∈ face 4 := (c.northDiff.inj.mem_image_iff
      Metric.sphere_subset_closedBall x.property).mp (c.north_face.ge m)
    exact ⟨c.south_inj ((c.same_map hx).symm.trans h),hx⟩
  · rintro ⟨rfl,hx⟩
    exact c.same_map hx

theorem cover : range c.northMap ∪ range c.southMap = univ := by
  apply eq_univ_of_forall
  intro x
  rcases halves_union.ge x.property with h|h
  · obtain ⟨y,hy,e⟩ := c.northDiff.onto h
    exact Or.inl ⟨⟨y,hy⟩,Subtype.ext e⟩
  · obtain ⟨y,hy,e⟩ := c.southDiff.onto h
    exact Or.inr ⟨⟨y,hy⟩,Subtype.ext e⟩

end DoubleChart
end Brunnian.StandardDisk
