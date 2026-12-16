module

public import Brunnian.Atlas.Transfer
public import Brunnian.Partner.Complement

/-!
# Interior and boundary in an abstract atlas

The interior is read from the model at the center of each chart.
The same test in *any* chart containing the point gives the same
answer. It agrees with the intrinsic interior in every realization.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

variable {n : ℕ} {E : Type} [TopologicalSpace E]

def Atlas.interior (A : Atlas n E) : Set E :=
  {x | A.coord x x ∈ inside n (A.model x).pts}

def Atlas.boundary (A : Atlas n E) : Set E := A.interiorᶜ

namespace Realization

variable {A : Atlas n E} (P : Realization A)

theorem inside_iff {x i : E} (hx : x ∈ (A.chart i).source) :
    P.point x ∈ inside n P.body.pts ↔ A.coord i x ∈ inside n (A.model i).pts := by
  obtain ⟨u,hu,eq⟩ := P.compat i
  obtain ⟨U,hU,eu⟩ := relative_open ((A.chart i).open_source.preimage P.identify.continuous)
  obtain ⟨W,hW,ew⟩ := relative_open (A.chart i).open_target
  rw [eu,ew] at hu
  have hx' : P.point x ∈ P.body.pts ∩ U := by
    rw [← eu]
    exact ⟨P.identify.symm x,by simpa using hx,rfl⟩
  have hu' : u (P.point x) = A.coord i x := by
    simpa [point] using eq (P.identify.symm x) (by simpa using hx)
  rw [← hu']
  have key : P.point x ∈ inside n (P.body.pts ∩ U) ↔
      u (P.point x) ∈ inside n ((A.model i).pts ∩ W) :=
    and_congr (iff_of_true hx' (hu.maps hx')) (hu.modeledAt_iff hx')
  rw [Partner.inside_inter_open _ _ hU,Partner.inside_inter_open _ _ hW] at key
  exact ⟨fun h => (key.mp ⟨h,hx'.2⟩).1,fun h => (key.mpr ⟨h,(hu.maps hx').2⟩).1⟩

theorem mem_interior (x : E) : P.point x ∈ inside n P.body.pts ↔ x ∈ A.interior :=
  P.inside_iff (A.center x)

include P in
theorem interior_test {x i : E} (hx : x ∈ (A.chart i).source) :
    x ∈ A.interior ↔ A.coord i x ∈ inside n (A.model i).pts :=
  (P.mem_interior x).symm.trans (P.inside_iff hx)

theorem interior : P.point '' A.interior = inside n P.body.pts := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (P.mem_interior x).mpr hx
  · intro y hy
    obtain ⟨x,_,rfl⟩ := P.full.ge (inside_subset hy)
    exact mem_image_of_mem _ ((P.mem_interior x).mp hy)

theorem boundary : P.point '' A.boundary = edge n P.body.pts := by
  rw [edge,← P.interior,← P.full,← (P.inj.injOn (s := univ)).image_sdiff_subset (subset_univ _)]
  congr 1
  ext x
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

theorem compact [CompactSpace E] : P.body.Compact := by
  rw [Body.Compact,← P.full]
  exact isCompact_univ.image P.embedding.continuous

end Realization
end Brunnian.Classifying
