import EmbeddedSurfaces.Geometry.SeedMarkedProduct
import EmbeddedSurfaces.Geometry.SeedDiskItinerary

/-! Project an actual disk-dual surface itinerary to the marked page. The
projection remembers membership in each individual disk, at every time,
because the marking is pointwise on the whole disk. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageProjection
open ProductMarking
variable {g : ℕ}

def project : C(body g,Page g) := ContinuousMap.fst.comp (actual g : C(body g,Page g × unitInterval))
def arc (i : Fin g) : C(unitInterval,Page g) :=
  ⟨fun u => Quotient.mk _ (port i false u),continuous_quotient_mk'.comp (port i false).continuous⟩

theorem disk_iff (x : body g) (i : Fin g) :
    x.val ∈ range (VerticalDisk.diskMap i) ↔ project x ∈ range (arc i) := by
  constructor
  · rintro ⟨w,h⟩
    have e : x = ⟨_,VerticalDisk.in_body i w⟩ := Subtype.ext h.symm
    rw [e]
    exact ⟨(diskParameter w).1,(congrArg Prod.fst (actual_disk i false w)).symm⟩
  · rintro ⟨s,h⟩
    let w := diskParameter.symm (s,(actual g x).2)
    have hw : diskParameter w=(s,(actual g x).2) := diskParameter.apply_symm_apply _
    have e := actual_disk i false w
    rw [hw] at e
    have H := (actual g).injective (e.trans (Prod.ext h rfl))
    exact ⟨w,congrArg Subtype.val H⟩

def sourceProjection : C(surface g,Page g) := project.comp BoundaryDual.inclusion

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (d : Fin g → ℝ)
    (hd : ∀ i,0<d i)

def dualLoop (q : DiskAccess.outside p L d) (i : Fin g) (z : Circle) :
    Path (sourceProjection q.val) (sourceProjection q.val) :=
  (DiskItinerary.loop p L d hd q i z).map sourceProjection.continuous

include hd in
theorem crossing (i j : Fin g) (z : Circle) (t : unitInterval) :
    sourceProjection (DiskItinerary.track p L d i z t) ∈ range (arc j) ↔
      j=i ∧ t.val=1/2 :=
  (disk_iff _ j).symm.trans (DiskItinerary.track_disk p L d hd i j z t)

include hd in
theorem access_avoids (q : DiskAccess.outside p L d) (j : Fin g) :
    sourceProjection q.val ∉ range (arc j) := fun h =>
  DiskAccess.outside_clean p L hd q.property j ((disk_iff _ j).mpr h)

end EmbeddedSurfaces.Geometry.Seed.PageProjection
