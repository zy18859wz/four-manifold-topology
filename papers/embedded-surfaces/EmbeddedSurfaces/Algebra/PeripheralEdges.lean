import EmbeddedSurfaces.Algebra.RimRetraction
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Coset.Basic

/-! The unordered pair of incident edges at a product vertex traversed by the
longitude, in the left-coset model for the edges of a Bass–Serre tree. -/

namespace EmbeddedSurfaces.PeripheralEdges

open scoped Pointwise
open MulAction

/-- Translating a point by an element centralizing its stabilizer produces
a pair with exactly the original stabilizer, provided the square of the
translator does not return to the original point. -/
theorem stabilizer_pair {G X : Type*} [Group G] [MulAction G X]
    (e : X) (t : G) (hc : ∀ a ∈ stabilizer G e, Commute a t)
    (hsq : t ^ 2 ∉ stabilizer G e) :
    stabilizer G ({e, t • e} : Set X) = stabilizer G e := by
  have hfix (a : G) (ha : a ∈ stabilizer G e) : a • (t • e) = t • e := by
    rw [← mul_smul, (hc a ha).eq, mul_smul, mem_stabilizer_iff.mp ha]
  apply le_antisymm
  · intro g hg
    have hi (x) (hx : x ∈ ({e, t • e} : Set X)) : g • x ∈ ({e, t • e} : Set X) := by
      rw [← mem_stabilizer_iff.mp hg]
      exact ⟨x,hx,rfl⟩
    rcases (Set.mem_insert_iff.mp (hi e (by simp))) with he | he
    · exact he
    · have hge : g • e = t • e := he
      have hk : t⁻¹ * g ∈ stabilizer G e := by
        rw [mem_stabilizer_iff, mul_smul, hge, inv_smul_smul]
      have hgt : g • (t • e) = t • (t • e) := by
        simpa [mul_smul] using congrArg (t • ·) (hfix _ hk)
      have hm := hi (t • e) (by simp)
      rw [hgt] at hm
      rcases Set.mem_insert_iff.mp hm with h | h
      · exact (hsq (by simpa [mem_stabilizer_iff, sq, mul_smul] using h)).elim
      · have hh : t • e = e := (smul_left_cancel_iff t).mp h
        exact (hsq (by simp [mem_stabilizer_iff, sq, mul_smul, hh])).elim
  · apply (le_stabilizer_iff_smul_le _ _).mpr
    rintro a ha _ ⟨x, hx, rfl⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simp [mem_stabilizer_iff.mp ha]
    · rw [show x = t • e from hx]
      simpa only [hfix a ha] using (show t • e ∈ ({e, t • e} : Set X) by simp)

/-- The ambient group acts on edge cosets by left translation. Only the
injective product-vertex map is needed to compute the pair stabilizer.
Peripheral independence is used solely to exclude a longitude square from
the meridian subgroup. -/
theorem product_vertex_pair {K H : Type*} [Group K] [Group H]
    (j : K × RimSurgery.Cyclic →* H) (hj : Function.Injective j)
    (m ℓ : K) (hc : Commute m ℓ) (hind : ℓ ^ 2 ∉ Subgroup.zpowers m) :
    let E := (j.comp (RimSurgery.knotEdge m)).range
    let t := j (ℓ,1)
    stabilizer H ({(E : Set H), t • (E : Set H)} : Set (Set H)) = E := by
  let E := (j.comp (RimSurgery.knotEdge m)).range
  let t := j (ℓ,1)
  have he : stabilizer H (E : Set H) = E := by
    ext u
    simpa only [mem_stabilizer_iff, one_smul, mul_one, Subgroup.inv_mem_iff] using
      (leftCoset_eq_iff E (x := u) (y := 1))
  change stabilizer H ({(E : Set H), t • (E : Set H)} : Set (Set H)) = E
  refine (stabilizer_pair (E : Set H) t ?_ ?_).trans he
  · rw [he]
    rintro _ ⟨⟨n,z⟩,rfl⟩
    exact (Commute.prod (hc.zpow_left n.toAdd) (Commute.one_right z)).map j
  · rw [he]
    rintro ⟨⟨n,z⟩,h⟩
    apply hind
    refine ⟨n.toAdd, ?_⟩
    change j (m ^ n.toAdd,z) = j (ℓ,1) ^ 2 at h
    rw [← map_pow] at h
    exact congrArg Prod.fst (hj h)

end EmbeddedSurfaces.PeripheralEdges
