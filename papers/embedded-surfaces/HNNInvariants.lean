import HNNSurgery

/-! Preservation of the two based normalization properties under HNN
longitude insertion, and persistence of a nonabelian meridian centralizer.
These provide old-stage inputs used again in the following step. -/
namespace EmbeddedSurfaces.HNNLongitude
open Alexander
universe u v w
variable {R : Type w} [Group R] {P : Type v} [Group P]
    {G K : Type u} [Group G] [Group K]
variable (c : Cut R) (pres : P ≃* c.extension)
    (a : Marking G) (b : Marking K) (ρ : P →* G) (hc : Commute a.meridian (slope c pres ρ))
    (ℓ : K) (ε : ℤˣ)

/-- The old image and the signed longitude generate a subgroup containing
the new push-off image on all based loops. -/
theorem pushOff_mem (S : Subgroup (Target c pres a b ρ hc))
    (hold : ∀ p, i c pres a b ρ hc (ρ p) ∈ S) (hℓ : longitude c pres a b ρ hc ℓ ε ∈ S)
    (p : P) : pushOff c pres a b ρ hc ℓ ε p ∈ S := by
  let f := pushOff c pres a b ρ hc ℓ ε
  suffices hgen : ∀ x : c.extension, f (pres.symm x) ∈ S by simpa using hgen (pres p)
  intro x
  induction x using HNNExtension.induction_on with
  | of g =>
    change f (cutInclusion c pres g) ∈ S
    rw [show f = pushOff c pres a b ρ hc ℓ ε from rfl,pushOff_on_cut]
    exact hold _
  | t =>
    change f (crossing c pres) ∈ S
    rw [show f = pushOff c pres a b ρ hc ℓ ε from rfl,pushOff_on_crossing]
    exact S.mul_mem (hold _) hℓ
  | mul x y hx hy => simpa only [map_mul] using S.mul_mem hx hy
  | inv x hx => simpa only [map_inv] using S.inv_mem hx

/-- Normalized push-offs have zero homology on every loop after insertion
of a longitude in the derived group of the knot. -/
theorem pushOff_mem_derived (hold : ∀ p, ρ p ∈ commutator G) (hℓ : ℓ ∈ commutator K)
    (p : P) : pushOff c pres a b ρ hc ℓ ε p ∈ commutator _ := by
  apply pushOff_mem
  · intro x
    have himg := Subgroup.mem_map_of_mem (i c pres a b ρ hc) (hold x)
    rw [map_commutator_eq] at himg
    exact Subgroup.commutator_mono le_top le_top himg
  · apply Subgroup.zpow_mem
    let ι := (j c pres a b ρ hc).comp (MonoidHom.inl K RimSurgery.Cyclic)
    have himg := Subgroup.mem_map_of_mem ι hℓ
    rw [map_commutator_eq] at himg
    exact Subgroup.commutator_mono le_top le_top himg

/-- When the old loops commute with the based meridian, a peripheral
longitude preserves this property for all loops in the new push-off. -/
theorem pushOff_commutes_meridian (hold : ∀ p, Commute a.meridian (ρ p))
    (hℓ : Commute b.meridian ℓ) (p : P) :
    Commute (j c pres a b ρ hc (b.meridian,1)) (pushOff c pres a b ρ hc ℓ ε p) := by
  apply Commute.symm
  apply Subgroup.mem_centralizer_singleton_iff.mp
  apply pushOff_mem
  · intro x
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [ConcreteRimStep.meridian_identification a b ρ (curve c pres) hc]
    exact ((hold x).map (i c pres a b ρ hc)).symm
  · apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Commute.zpow_left
    exact (hℓ.symm.prod (Commute.one_right _)).map (j c pres a b ρ hc)

end EmbeddedSurfaces.HNNLongitude

namespace EmbeddedSurfaces.RecognizedTower
open ProductRecognition
universe u v
variable {P : Type v} [Group P] {s : State.{u} P} {k : MarkedGroup.{u}} {d : P}

/-- Old witnesses to a nonabelian meridian centralizer survive inclusion in
the new exterior. Their noncommutativity is detected by the collapse. -/
theorem Surgery.meridian_nonabelian (t : Surgery s k d) :
    ∃ x y : t.result.carrier, Commute x t.result.mark.meridian ∧
      Commute y t.result.mark.meridian ∧ ¬Commute x y := by
  obtain ⟨x,y,hx,hy,hxy⟩ := t.conditions.meridianNonabelian
  let i := oldVertex s.mark k.mark (s.pushOff d) t.commute
  let r := RimSurgery.collapse (Alexander.Rim.oldEdge s.mark (s.pushOff d) t.commute)
    k.mark.meridian t.abelianization t.positive
  have hm : t.result.mark.meridian = i s.mark.meridian :=
    ConcreteRimStep.meridian_identification s.mark k.mark s.pushOff d t.commute
  refine ⟨i x,i y,hm ▸ hx.map i,hm ▸ hy.map i,?_⟩
  intro h
  have hr : ∀ z : s.carrier, r (i z) = z := fun z => RimSurgery.collapse_old _ _ _ _ z
  exact hxy ((congrArg₂ (fun u v : s.carrier => Commute u v) (hr x) (hr y)).mp (h.map r))

end EmbeddedSurfaces.RecognizedTower
