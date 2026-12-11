import SurfaceConcordance.GlueSixCharacter

/-! Count the fibers of the connected covering from its actual monodromy.
The only existence input for a covering is the existing subgroup-cover theorem. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


section
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [PathConnectedSpace E]
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) {x : X}
    (e : (p : E → X) ⁻¹' {x})

theorem fixed_iff (γ : FundamentalGroup X x) :
    hp.monodromyPerm x γ e = e ↔ γ ∈ (FundamentalGroup.mapOfEq p e.2).range := by
  constructor
  · intro h
    refine ⟨.of ((hp.liftPathQuotient γ.asHom e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.map_cast]
    have hm := hp.map_liftPathQuotient γ.asHom e
    change (hp.liftPathQuotient γ.asHom e).map p = _ at hm
    rw [hm,Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]
  · rintro ⟨b,rfl⟩
    apply hp.monodromy_eq_of_map_eq b.asHom
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl

theorem orbit_surjective : Function.Surjective (fun g => hp.monodromyPerm x g e) := by
  intro z
  let l : Path.Homotopic.Quotient e.val z.val := ⟦PathConnectedSpace.somePath e.val z.val⟧
  refine ⟨.of ((l.map p).cast e.property.symm z.property.symm),?_⟩
  refine hp.monodromy_eq_of_map_eq (γ := (l.map p).cast e.property.symm z.property.symm) (ex:=e) (ey:=z) l ?_
  change l.map p = _
  rw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]

theorem colors (χ : FundamentalGroup X x →* Bit)
    (onto : Function.Surjective χ) (im : (FundamentalGroup.mapOfEq p e.2).range = χ.ker) :
    ∃ b : ((p : E → X) ⁻¹' {x}) ≃ Bit, ∀ g,b (hp.monodromyPerm x g e) = χ g := by
  let m := hp.monodromyPerm x
  have iff (g h : FundamentalGroup X x) : m g e = m h e ↔ χ g = χ h := by
    have a := fixed_iff p hp e (h⁻¹ * g)
    rw [im,MonoidHom.mem_ker,map_mul χ,map_inv χ,inv_mul_eq_one] at a
    change m (h⁻¹ * g) e = e ↔ χ h = χ g at a
    rw [map_mul,map_inv,Equiv.Perm.mul_apply] at a
    exact ((m h).symm_apply_eq.symm.trans a).trans eq_comm
  choose s hs using orbit_surjective p hp e
  let col (y : (p : E → X) ⁻¹' {x}) := χ (s y)
  have defn (g) : col (m g e) = χ g := (iff _ _).mp (hs _)
  have bij : Function.Bijective col := by
    constructor
    · intro y z eq
      exact (hs y).symm.trans (((iff (s y) (s z)).mpr eq).trans (hs z))
    · intro a
      obtain ⟨g,rfl⟩ := onto a
      exact ⟨m g e,defn g⟩
  exact ⟨Equiv.ofBijective col bij,defn⟩

end


theorem onto_of_odd {G : Type*} [Group G] (χ : G →* Bit) (b : G) (hb : χ b = oddBit) :
    Function.Surjective χ := by
  have all : ∀ a : Bit,a = 1 ∨ a = oddBit := by decide
  intro a
  rcases all a with rfl|rfl
  · exact ⟨1,map_one χ⟩
  · exact ⟨b,hb⟩

theorem two_fibers {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    (χ : FundamentalGroup X x →* Bit) (onto : Function.Surjective χ)
    (C : SubgroupCover x χ.ker) (y : X) :
    Nat.card ((C.projection : C.Total → X) ⁻¹' {y}) = 2 := by
  obtain ⟨b,_⟩ := colors C.projection C.covering (x:=x) ⟨C.point,C.over⟩ χ onto C.image_eq
  let a : Path.Homotopic.Quotient x y := ⟦PathConnectedSpace.somePath x y⟧
  rw [← Nat.card_congr (Equiv.ofBijective _ (C.covering.monodromy_bijective a)),
    Nat.card_congr b,Nat.card_eq_fintype_card]
  decide

end SurfaceConcordance.Sum.Glue.Six
