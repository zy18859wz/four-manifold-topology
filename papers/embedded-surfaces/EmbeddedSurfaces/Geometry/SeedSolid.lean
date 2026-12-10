import EmbeddedSurfaces.Geometry.SeedSpine
import EmbeddedSurfaces.Geometry.SeedDisks

/-! Vertical contraction of the actual solid, with the family of properly
embedded disks removed when specified. -/
noncomputable section
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed

/-- Contracting vertically respects any restriction on the planar projection. -/
def solidOver (g : ℕ) (s : Set Plane) : Set Space := body g ∩ (xy ⁻¹' s)
def floorOver (g : ℕ) (s : Set Plane) : Set Plane := domain g ∩ s

def projection (g : ℕ) (s : Set Plane) : C(solidOver g s, floorOver g s) where
  toFun q := ⟨xy q.val,(profile_nonneg_iff _ _).mp (by
    have h := q.property.1
    change q.val.2.2^2-profile g (xy q.val) ≤ 0 at h
    linarith [sq_nonneg q.val.2.2]),q.property.2⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold xy; fun_prop

def floorInclusion (g : ℕ) (s : Set Plane) : C(floorOver g s,solidOver g s) where
  toFun q := ⟨point q.val 0,by
    refine ⟨?_,q.property.2⟩
    change 0^2-profile g q.val ≤ 0
    linarith [(profile_nonneg_iff g q.val).mpr q.property.1]⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold point; fun_prop

def shrinkHeight (g : ℕ) (s : Set Plane) :
    (ContinuousMap.id (solidOver g s)).Homotopy ((floorInclusion g s).comp (projection g s)) where
  toFun q := ⟨point (xy q.2.val) ((1-q.1.val)*q.2.val.2.2),by
    refine ⟨?_,q.2.property.2⟩
    have h := q.2.property.1
    change q.2.val.2.2^2-profile g (xy q.2.val) ≤ 0 at h
    change ((1-q.1.val)*q.2.val.2.2)^2-profile g (xy q.2.val) ≤ 0
    have hsq : (1-q.1.val)^2 ≤ 1 := by
      simpa using sq_le_sq' (a:=1-q.1.val) (b:=1) (by linarith [q.1.property.2]) (by linarith [q.1.property.1])
    rw [mul_pow]; linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg q.2.val.2.2)]⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold point xy; fun_prop
  map_zero_left q := by apply Subtype.ext; simp [point,xy]
  map_one_left q := by apply Subtype.ext; simp [point,xy,floorInclusion,projection]

theorem shrink_fixes (g : ℕ) (s : Set Plane) (t : unitInterval) (q : floorOver g s) :
    shrinkHeight g s (t,floorInclusion g s q) = floorInclusion g s q := by
  apply Subtype.ext
  change point q.val ((1-t.val)*0) = point q.val 0
  rw [mul_zero]

def solidFloorEquiv (g : ℕ) (s : Set Plane) : ContinuousMap.HomotopyEquiv (solidOver g s) (floorOver g s) where
  toFun := projection g s
  invFun := floorInclusion g s
  left_inv := ⟨(shrinkHeight g s).symm⟩
  right_inv := .refl _

/-- The slits go upwards from the inner circle at x=cᵢ. -/
def slits (g : ℕ) : Set Plane := {p | ∀ i : Fin g, ¬(p.1=center i ∧ 1≤p.2)}

theorem removed_disks (g : ℕ) :
    body g \ (⋃ i : Fin g, range (VerticalDisk.diskMap i)) = solidOver g (slits g) := by
  ext q
  simp only [mem_diff,mem_iUnion,VerticalDisk.range_eq_slice,mem_inter_iff,Set.mem_setOf_eq,not_exists]
  change (_ ∧ ∀ i : Fin g, ¬ (_ ∧ _)) ↔ _ ∧ ∀ i : Fin g, ¬ _
  exact ⟨fun h => ⟨h.1,fun i hi => h.2 i ⟨h.1,hi⟩⟩,fun h => ⟨h.1,fun i hi => h.2 i hi.2⟩⟩

def cutFloorEquiv (g : ℕ) : ContinuousMap.HomotopyEquiv
    ↥(body g \ (⋃ i : Fin g, range (VerticalDisk.diskMap i))) (floorOver g (slits g)) :=
  (Homeomorph.setCongr (removed_disks g)).toHomotopyEquiv.trans (solidFloorEquiv g (slits g))

def solidSpineEquiv (g : ℕ) : ContinuousMap.HomotopyEquiv (body g) (spine g) := by
  have hb : solidOver g univ = body g := by ext q; simp [solidOver]
  have hd : floorOver g univ = domain g := by simp [floorOver]
  exact (Homeomorph.setCongr hb.symm).toHomotopyEquiv.trans
    ((solidFloorEquiv g univ).trans ((Homeomorph.setCongr hd).toHomotopyEquiv.trans (planarSpineEquiv g)))

end EmbeddedSurfaces.Geometry.Seed
