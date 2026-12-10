import EmbeddedSurfaces.Algebra.ConcreteRimStep
import Mathlib.GroupTheory.HNNExtension

/-! A cut-surface HNN presentation gives the longitude-inserted push-off
of §8. The input specifies an actual group isomorphism from the source
group to the HNN extension, including the oriented boundary relation.
The asserted identification with the topology of a cut surface is separate. -/
namespace EmbeddedSurfaces.HNNLongitude
open Amalgam Alexander
universe v w u
variable {R : Type w} [Group R] {P : Type v} [Group P]
variable {G K : Type u} [Group G] [Group K]

/-- Two based oriented boundary loops of the cut-open surface; gluing
sends the positive boundary generator to the negative-side based loop. -/
structure Cut (R : Type w) [Group R] where
  plus : R
  minus : R
  glue : Subgroup.zpowers plus ≃* Subgroup.zpowers minus
  orientation : (glue ⟨plus,Subgroup.mem_zpowers plus⟩ : R) = minus

abbrev Cut.extension (c : Cut R) := HNNExtension R (Subgroup.zpowers c.plus) (Subgroup.zpowers c.minus) c.glue

variable (c : Cut R) (presentation : P ≃* c.extension)

/-- Reinsert the cut group as the based loops away from the removed annulus. -/
def cutInclusion : R →* P := presentation.symm.toMonoidHom.comp HNNExtension.of

/-- The based oriented surgery curve on the positive boundary. -/
def curve : P := cutInclusion c presentation c.plus

/-- The loop crossing the annulus once. -/
def crossing : P := presentation.symm HNNExtension.t

theorem boundary_relation :
    MulAut.conj (crossing c presentation) (curve c presentation) = cutInclusion c presentation c.minus := by
  have h := HNNExtension.equiv_eq_conj (φ := c.glue) ⟨c.plus,Subgroup.mem_zpowers c.plus⟩
  rw [c.orientation] at h
  exact (by simpa [crossing,curve,cutInclusion,MulAut.conj_apply] using congrArg presentation.symm h.symm)

section Lift
variable {H : Type*} [Group H] (f : c.extension →* H) (z : H)
    (hz : Commute z (f (HNNExtension.of c.plus)))

/-- The HNN universal property permits multiplication of the stable-letter
image on the right by a longitude commuting with the positive boundary. -/
def insert : c.extension →* H := HNNExtension.lift (f.comp HNNExtension.of) (f HNNExtension.t * z) (by
  rintro ⟨g,hg⟩
  obtain ⟨n,hn⟩ := hg
  have hcomm : Commute z (f (HNNExtension.of g)) := by
    rw [← hn]
    simpa only [map_zpow] using hz.zpow_right n
  have he := congrArg f (HNNExtension.t_mul_of (φ := c.glue) ⟨g, by exact ⟨n,hn⟩⟩)
  simp only [map_mul] at he
  change f HNNExtension.t * z * f (HNNExtension.of g) = _ * (f HNNExtension.t * z)
  rw [mul_assoc,hcomm.eq,← mul_assoc,he,mul_assoc]
  rfl)

@[simp] theorem insert_vertex (v : R) : insert c f z hz (HNNExtension.of v) = f (HNNExtension.of v) :=
  HNNExtension.lift_of .. 

@[simp] theorem insert_crossing : insert c f z hz HNNExtension.t = f HNNExtension.t * z :=
  HNNExtension.lift_t ..

/-- Killing the longitude restores the complete old homomorphism on the
HNN extension, including every nontrivial reduced word. -/
theorem kill_insert {D : Type*} [Group D] (r : H →* D) (hr : r z = 1) :
    r.comp (insert c f z hz) = r.comp f := by
  apply HNNExtension.hom_ext
  · exact MonoidHom.ext fun v => congrArg r (insert_vertex c f z hz v)
  · simp [hr]
end Lift

variable (a : Marking G) (b : Marking K) (ρ : P →* G)
abbrev slope := ρ (curve c presentation)
variable (hc : Commute a.meridian (slope c presentation ρ))
abbrev Target := Rim.Pushout a b (slope c presentation ρ) hc
abbrev i := left (Rim.oldEdge a (slope c presentation ρ) hc) (RimSurgery.knotEdge b.meridian)
abbrev j := right (Rim.oldEdge a (slope c presentation ρ) hc) (RimSurgery.knotEdge b.meridian)
private abbrev old := (i c presentation a b ρ hc).comp (ρ.comp presentation.symm.toMonoidHom)

variable (ℓ : K) (ε : ℤˣ)

/-- The signed oriented longitude inside the actual product vertex. -/
def longitude : Target c presentation a b ρ hc := j c presentation a b ρ hc (ℓ,1) ^ (ε : ℤ)

private theorem longitude_commutes :
    Commute (longitude c presentation a b ρ hc ℓ ε)
      (old c presentation a b ρ hc (HNNExtension.of c.plus)) := by
  change Commute _ (i c presentation a b ρ hc (ρ (curve c presentation)))
  rw [← ConcreteRimStep.slope_identification a b ρ (curve c presentation) hc]
  apply Commute.zpow_left
  exact ((Commute.prod (Commute.one_right ℓ) (Commute.one_left (Multiplicative.ofAdd 1))).map
    (j c presentation a b ρ hc))

/-- The positive side remains based at the chosen cut-surface vertex.
A conjugate presentation supplies any other basing. -/
def pushOff : P →* Target c presentation a b ρ hc :=
  (insert c _ _ (longitude_commutes c presentation a b ρ hc ℓ ε)).comp presentation.toMonoidHom

theorem pushOff_on_cut (v : R) :
    pushOff c presentation a b ρ hc ℓ ε (cutInclusion c presentation v) =
      i c presentation a b ρ hc (ρ (cutInclusion c presentation v)) := by
  unfold pushOff
  rw [MonoidHom.comp_apply]
  change insert c _ _ _ (presentation (presentation.symm (HNNExtension.of v))) = _
  rw [presentation.apply_symm_apply,insert_vertex]
  rfl

theorem pushOff_on_crossing :
    pushOff c presentation a b ρ hc ℓ ε (crossing c presentation) =
      i c presentation a b ρ hc (ρ (crossing c presentation)) * longitude c presentation a b ρ hc ℓ ε := by
  unfold pushOff
  rw [MonoidHom.comp_apply]
  change insert c _ _ _ (presentation (presentation.symm HNNExtension.t)) = _
  rw [presentation.apply_symm_apply,insert_crossing]
  rfl

/-- The creation-stage cyclic slope equality follows from the old/new
edge identification and the unchanged cut subgroup. -/
theorem creation :
    Subgroup.zpowers (pushOff c presentation a b ρ hc ℓ ε (curve c presentation)) =
      Subgroup.zpowers (j c presentation a b ρ hc (1,Multiplicative.ofAdd 1)) := by
  change Subgroup.zpowers (pushOff c presentation a b ρ hc ℓ ε (cutInclusion c presentation c.plus)) = _
  rw [pushOff_on_cut]
  exact congrArg Subgroup.zpowers (ConcreteRimStep.slope_identification a b ρ (curve c presentation) hc).symm

/-- Collapse compatibility for every element of the presented surface
group. Only null homology of the chosen knot longitude is used. -/
theorem collapse_pushOff (e : Group.Abelianization K ≃* RimSurgery.Cyclic)
    (hp : e (Group.Abelianization.of b.meridian) = Multiplicative.ofAdd 1)
    (hℓ : ℓ ∈ commutator K) :
    let r := RimSurgery.collapse (Rim.oldEdge a (slope c presentation ρ) hc) b.meridian e hp
    r.comp (pushOff c presentation a b ρ hc ℓ ε) = ρ := by
  let r := RimSurgery.collapse (Rim.oldEdge a (slope c presentation ρ) hc) b.meridian e hp
  have hkill : r (longitude c presentation a b ρ hc ℓ ε) = 1 := by
    rw [longitude,map_zpow,RimSurgery.collapse_longitude _ _ _ _ _ hℓ,one_zpow]
  have he := kill_insert c _ _ (longitude_commutes c presentation a b ρ hc ℓ ε) r hkill
  apply MonoidHom.ext
  intro p
  have h' := DFunLike.congr_fun he (presentation p)
  change r (pushOff c presentation a b ρ hc ℓ ε p) = _
  change r (pushOff c presentation a b ρ hc ℓ ε p) = r (i c presentation a b ρ hc (ρ (presentation.symm (presentation p)))) at h'
  rw [presentation.symm_apply_apply] at h'
  exact h'.trans (RimSurgery.collapse_old _ _ _ _ _)

end EmbeddedSurfaces.HNNLongitude
