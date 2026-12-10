import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Meridian conjugacy reflection on the two vertex groups (v2 §10). -/

namespace EmbeddedSurfaces.MeridianConjugacy
open Amalgam Alexander
universe u
variable {G K : Type u} [Group G] [Group K] (a : Marking G) (b : Marking K)
variable (h : G) (hc : Commute a.meridian h) (hz : a.character h = 1)

abbrev productVertex := right (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)
abbrev oldVertex := left (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)

private theorem same_mark : productVertex a b h hc (b.meridian,1) = oldVertex a b h hc a.meridian := by
  have he := edge_identification (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)
    (Multiplicative.ofAdd 1,1)
  change oldVertex a b h hc (a.meridian ^ (1 : ℤ) * h ^ (0 : ℤ)) =
    productVertex a b h hc (b.meridian ^ (1 : ℤ),1) at he
  simpa using he.symm

/-- Retraction to the old group reflects the entire marked conjugacy class
for elements of that group. -/
theorem left_iff (g : G) :
    (∃ q : Rim.Pushout a b h hc, oldVertex a b h hc g = MulAut.conj q (productVertex a b h hc (b.meridian,1))) ↔
      ∃ p : G, g = MulAut.conj p a.meridian := by
  rw [same_mark]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨Rim.toOld a b h hc q,?_⟩
    simpa [MulAut.conj_apply,Rim.toOld,oldVertex] using congrArg (Rim.toOld a b h hc) hq
  · rintro ⟨q,rfl⟩
    exact ⟨oldVertex a b h hc q,by simp [MulAut.conj_apply]⟩

private def knotProjection : Rim.Pushout a b h hc →* K :=
  lift (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian) ((powers b).comp a.character)
    (MonoidHom.fst K RimSurgery.Cyclic) (by
      apply MonoidHom.ext
      intro z
      exact congrArg (powers b) (Rim.character_oldEdge a h hc hz z))

private theorem knotProjection_product (k : K × RimSurgery.Cyclic) :
    knotProjection a b h hc hz (productVertex a b h hc k) = k.1 := lift_right _ _ _ _ _ _

include hz in
/-- The circle coordinate of a conjugate meridian in the product vertex
vanishes. Otherwise a nonabelian conjugate of the meridian centralizer
would be contained in the abelian edge group. The second retraction
then recovers conjugacy to the marked knot meridian in the knot factor. -/
theorem right_iff
    (nonab : ∃ g l : G, Commute g a.meridian ∧ Commute l a.meridian ∧ ¬Commute g l)
    (clean : ∀ n : ℤ, n ≠ 0 → Subgroup.centralizer {a.meridian * h ^ n} ≤
      (Rim.oldEdge a h hc).range)
    (u : K × RimSurgery.Cyclic) :
    (∃ q : Rim.Pushout a b h hc, productVertex a b h hc u = MulAut.conj q (productVertex a b h hc (b.meridian,1))) ↔
      ∃ p : K × RimSurgery.Cyclic, u = MulAut.conj p (b.meridian,1) := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨k,z⟩ := u
    let r := Rim.toOld a b h hc
    have he := congrArg r hq
    rw [same_mark] at he
    change r (productVertex a b h hc (k,z)) = r (MulAut.conj q (oldVertex a b h hc a.meridian)) at he
    have hOld : a.meridian ^ (b.character k).toAdd * h ^ z.toAdd = MulAut.conj (r q) a.meridian := by
      change Rim.oldEdge a h hc (Rim.projEdge b (k,z)) = _
      simpa [r,Rim.toOld,productVertex,oldVertex,MulAut.conj_apply,retract_right,retract_left] using he
    have hash := congrArg a.character hOld
    simp only [map_mul,map_zpow,hz,one_zpow,mul_one,MulAut.conj_apply,map_inv,a.positive] at hash
    have hk : (b.character k).toAdd = 1 := by
      simpa using congrArg Multiplicative.toAdd hash
    rw [hk,zpow_one] at hOld
    have zzero : z.toAdd = 0 := by
      by_contra h
      obtain ⟨g,l,hg,hl,hgl⟩ := nonab
      let f := MulAut.conj (r q)
      have mem {v : G} (hv : Commute v a.meridian) : f v ∈ (Rim.oldEdge a _ hc).range :=
        clean _ h (Subgroup.mem_centralizer_singleton_iff.mpr (hOld ▸ hv.map f))
      obtain ⟨s,hs⟩ := mem hg
      obtain ⟨t,ht⟩ := mem hl
      apply hgl
      apply (commute_map_iff f.injective).mp
      rw [← hs,← ht]
      exact (Commute.all s t).map _
    have hproj := congrArg (knotProjection a b h hc hz) hq
    simp only [knotProjection_product,MulAut.conj_apply,map_mul,map_inv] at hproj
    refine ⟨(knotProjection a b h hc hz q,1),Prod.ext hproj ?_⟩
    exact Multiplicative.toAdd.injective (by simpa [MulAut.conj_apply] using zzero)
  · rintro ⟨q,rfl⟩
    exact ⟨productVertex a b h hc q,by simp [MulAut.conj_apply]⟩

end EmbeddedSurfaces.MeridianConjugacy
