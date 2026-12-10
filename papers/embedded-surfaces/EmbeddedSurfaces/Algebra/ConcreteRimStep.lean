import EmbeddedSurfaces.Algebra.MarkedRecognition
import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import EmbeddedSurfaces.Algebra.ReverseInduction

/-! The reverse-induction step for the concrete marked group pushout of a
rim surgery. The residual recognition input is explicit simultaneous-class
uniqueness. Existence of the marked pair, and its center, are proved here. -/
namespace EmbeddedSurfaces.ConcreteRimStep

open Amalgam Alexander ReverseInduction MarkedRecognition
open scoped commutatorElement
universe u v
variable {P : Type v} {G K : Type u} [Group P] [Group G] [Group K]
variable (a : Marking G) (b : Marking K) (ρ : P →* G) (d : P) (hc : Commute a.meridian (ρ d))

abbrev Pushout := Rim.Pushout a b (ρ d) hc
abbrev oldInc := Rim.oldEdge a (ρ d) hc
abbrev newInc := RimSurgery.knotEdge b.meridian
abbrev oldVertex := left (oldInc a ρ d hc) (newInc b)
abbrev productVertex := right (oldInc a ρ d hc) (newInc b)

private abbrev z1 := Multiplicative.ofAdd (1 : ℤ)

theorem slope_identification :
    productVertex a b ρ d hc (1,z1) = oldVertex a b ρ d hc (ρ d) := by
  have he := edge_identification (oldInc a ρ d hc) (newInc b) (1,z1)
  change oldVertex a b ρ d hc (a.meridian ^ (0 : ℤ) * ρ d ^ (1 : ℤ)) =
    productVertex a b ρ d hc (b.meridian ^ (0 : ℤ),z1) at he
  simpa using he.symm

theorem meridian_identification :
    productVertex a b ρ d hc (b.meridian,1) = oldVertex a b ρ d hc a.meridian := by
  have he := edge_identification (oldInc a ρ d hc) (newInc b) (z1,1)
  change oldVertex a b ρ d hc (a.meridian ^ (1 : ℤ) * ρ d ^ (0 : ℤ)) =
    productVertex a b ρ d hc (b.meridian ^ (1 : ℤ),1) at he
  simpa using he.symm

private theorem vertex_injective (hl : Function.Injective (oldInc a ρ d hc)) :
    Function.Injective (productVertex a b ρ d hc) := by
  apply Monoid.PushoutI.of_injective (i := true)
  intro i
  cases i
  · exact hl
  · exact (Rim.proj_split b).injective

theorem infinite_order_of_edge (hl : Function.Injective (oldInc a ρ d hc)) :
    ¬IsOfFinOrder d := by
  intro h
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  have hd : ρ d ^ n = 1 := by rw [← map_pow,he,map_one]
  have h' : oldInc a ρ d hc (1,Multiplicative.ofAdd (n : ℤ)) = 1 := by
    change a.meridian ^ (0 : ℤ) * ρ d ^ (n : ℤ) = 1
    simpa using hd
  have hab := hl (h'.trans (oldInc a ρ d hc).map_one.symm)
  have hz := congrArg (fun x : RimSurgery.Cyclic × RimSurgery.Cyclic => x.2.toAdd) hab
  change (n : ℤ) = 0 at hz
  omega

/-- The canonical pair in the actual pushout passes all five
meridian-marked centralizer tests, using the old-side transporter calculation
for the first rim-circle power only. -/
theorem realizes (hl : Function.Injective (oldInc a ρ d hc))
    (hK : Subgroup.center K = ⊥) (hn : ∃ k l : K, ¬Commute k l) (hd : ρ d ∈ commutator G)
    (hold : ∀ g : G, g⁻¹ * ρ d * g ∈ (oldInc a ρ d hc).range → g ∈ (oldInc a ρ d hc).range) :
    let j := productVertex a b ρ d hc
    Realizes (j (b.meridian,1)) b.meridian j.range ⟨j (b.meridian,1),⟨_,rfl⟩⟩ := by
  apply product_realizes _ (vertex_injective a b ρ d hc hl) hK hn
  · symm
    apply AmalgamCentralizer.rim_circle_centralizer (oldInc a ρ d hc) b.meridian hl
      (Rim.proj_split b).injective (1 : ℤ)
    change ∀ g : G, g⁻¹ * (a.meridian ^ (0 : ℤ) * ρ d ^ (1 : ℤ)) * g ∈ _ → _
    simpa using hold
  · rw [slope_identification]
    have hmap := Subgroup.mem_map_of_mem (oldVertex a b ρ d hc) hd
    rw [map_commutator_eq] at hmap
    exact Subgroup.commutator_mono le_top le_top hmap

def oldStage : Stage P := ⟨G,a.meridian,ρ⟩

def newStage (ψ : P →* Pushout a b ρ d hc) : Stage P :=
  ⟨Pushout a b ρ d hc,productVertex a b ρ d hc (b.meridian,1),ψ⟩

/-- Construct the actual §14 stage with its canonical retraction, positive
meridian, circle slope, cyclic center and intrinsic kernel. The remaining
inputs record geometric push-off/creation data, old-stage cyclic conjugacy,
the local transporter calculation, and uniqueness of a realizing pair. -/
noncomputable def step
    (e : Group.Abelianization K ≃* RimSurgery.Cyclic)
    (hp : e (Group.Abelianization.of b.meridian) = z1)
    (hl : Function.Injective (oldInc a ρ d hc)) (hK : Subgroup.center K = ⊥)
    (hn : ∃ k l : K, ¬Commute k l) (hd : ρ d ∈ commutator G)
    (hold : ∀ g : G, g⁻¹ * ρ d * g ∈ (oldInc a ρ d hc).range → g ∈ (oldInc a ρ d hc).range)
    (ψ : P →* Pushout a b ρ d hc) (basepoint : Pushout a b ρ d hc)
    (compat : ∀ p, RimSurgery.collapse (oldInc a ρ d hc) b.meridian e hp (ψ p) = ρ p)
    (create : Subgroup.zpowers (ψ d) = Subgroup.zpowers
      (MulAut.conj basepoint (productVertex a b ρ d hc (1,z1))))
    (oldConjugacy : CurveRecovery.reflectsCyclicConjugates ρ d)
    (uniqueClass : ∀ (C : Subgroup (Pushout a b ρ d hc)) (u : C),
      Realizes (productVertex a b ρ d hc (b.meridian,1)) b.meridian C u →
      ∃ q, C = (productVertex a b ρ d hc).range.map (MulAut.conj q).toMonoidHom ∧
        (u : Pushout a b ρ d hc) = MulAut.conj q (productVertex a b ρ d hc (b.meridian,1))) :
    Step (oldStage a ρ) (newStage a b ρ d hc ψ) d where
  r := RimSurgery.collapse (oldInc a ρ d hc) b.meridian e hp
  onto := retract_surjective _ _ _ _
  meridian := by
    change RimSurgery.collapse _ _ _ _ (productVertex a b ρ d hc _) = a.meridian
    rw [meridian_identification]
    exact RimSurgery.collapse_old _ _ _ _ _
  pushOff := compat
  vertex := (productVertex a b ρ d hc).range
  core := productVertex a b ρ d hc (1,z1)
  basing := basepoint
  creation := create
  center := vertex_center _ (vertex_injective a b ρ d hc hl) hK
  slope := by rw [slope_identification]; exact RimSurgery.collapse_old _ _ _ _ _
  kernel := RimSurgery.ker_collapse_vertex _ _ _ _
  recognizes := recognizes_of_unique (realizes a b ρ d hc hl hK hn hd hold) uniqueClass
  oldConjugacy := oldConjugacy
  infiniteOrder := infinite_order_of_edge a ρ d hc hl

end EmbeddedSurfaces.ConcreteRimStep
