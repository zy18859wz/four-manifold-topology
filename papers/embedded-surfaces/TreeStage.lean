import HNNSurgery
import CosetTreeMap

/-! The local tree inputs for a surgery step. The axis pointwise stabilizer,
old-edge transporter and reflection of cyclic conjugacy are all deduced. -/
namespace EmbeddedSurfaces.AxisRigidity
open TauCeti MulAction
variable {G : Type*} [Group G] (T : GTree G)

/-- A commuting elliptic meridian fixes the whole axis. Two dart stabilizers
whose intersection is bounded by its powers then determine the pointwise kernel. -/
theorem kernel_of_two_darts {μ h : G} (hyp : T.IsHyperbolic h) (comm : Commute μ h)
    (fixed : ∃ v : T.V, μ • v = v) (e f : T.E)
    (endpoints : ∀ i ∈ ({e,f} : Set T.E), T.src i ∈ T.axis h ∧ T.tgt i ∈ T.axis h)
    (bound : stabilizer G e ⊓ stabilizer G f ≤ Subgroup.zpowers μ) :
    fixingSubgroup G (T.axis h) = Subgroup.zpowers μ := by
  apply le_antisymm
  · intro g hg
    have he (i : T.E) (hi : i ∈ ({e,f} : Set T.E)) : g ∈ stabilizer G i := by
      apply T.isAcyclic.eq_of_src_eq_of_tgt_eq
      · rw [T.src_smul]; exact (mem_fixingSubgroup_iff G).1 hg _ (endpoints i hi).1
      · rw [T.tgt_smul]; exact (mem_fixingSubgroup_iff G).1 hg _ (endpoints i hi).2
    exact bound ⟨he e (by simp), he f (by simp)⟩
  · apply Subgroup.zpowers_le.mpr
    apply (mem_fixingSubgroup_iff G).mpr
    apply hyp.axis_subset (T.isConvex_fixedBy μ) _ fixed
    intro v
    change μ • h • v = h • v ↔ μ • v = v
    rw [← mul_smul, comm.eq, mul_smul]
    exact (MulAction.injective h).eq_iff

end EmbeddedSurfaces.AxisRigidity

namespace EmbeddedSurfaces.RecognizedTower
open TauCeti MulAction Alexander ProductRecognition
open SurfaceTree
open scoped Pointwise
universe u v w
variable {P : Type v} [Group P] (A : State.{u} P) (K : MarkedGroup.{u})
variable {R : Type w} [Group R] (C : HNNLongitude.Cut R) (pres : P ≃* C.extension)
local notation "d" => HNNLongitude.curve C pres

/-- Build a step directly from a subdivided surface span in an ambient
tree. The local checks concern vertices, darts, and group elements. -/
noncomputable def hnnSurgeryOfTree (T : GTree A.carrier)
    (D : HNNIncidence P) (S : D.Span T A.pushOff)
    (tree : D.subdivision.IsTree) (distinct : S.dart false ≠ S.dart true)
    (same : ∀ (i : Bool) (p : P), (D.offset i)⁻¹ * p * D.offset i ∈ D.vertex →
      A.pushOff p • S.dart i = S.dart i → p ∈ D.edge)
    (cross : ∀ p : P, p * D.stable ∈ D.vertex → A.pushOff p • S.dart true ≠ S.dart false)
    (types : ∀ g : A.carrier, g • S.v ≠ S.w)
    (central : ∀ p : P, Commute (A.pushOff p) A.mark.meridian)
    (hyp : T.IsHyperbolic (A.pushOff d)) (h : P)
    (mid : stabilizer A.carrier ({T.rev (S.dart false),T.rev (S.dart true)} : Set T.E) ≤
      Subgroup.zpowers A.mark.meridian ⊔ Subgroup.zpowers (A.pushOff h))
    (fixed : ∃ v : T.V, A.mark.meridian • v = v) (e f : T.E)
    (endpoints : ∀ i ∈ ({e,f} : Set T.E), T.src i ∈ T.axis (A.pushOff d) ∧ T.tgt i ∈ T.axis (A.pushOff d))
    (bound : stabilizer A.carrier e ⊓ stabilizer A.carrier f ≤ Subgroup.zpowers A.mark.meridian)
    (tf : ∀ x : A.carrier, x ^ 2 = 1 → x = 1)
    (alt : (∀ g ∈ stabilizer A.carrier (T.axis (A.pushOff d)), ∃ n : ℤ,
      ∀ v ∈ T.axis (A.pushOff d), g • v = A.pushOff d ^ n • v) ∨
      (A.mark.character (A.pushOff d) = 1 ∧ FreeBoundary.RootFree (A.pushOff d)))
    (hd : A.pushOff d ∈ commutator A.carrier)
    (hm : ∃ x y : A.carrier, Commute x A.mark.meridian ∧ Commute y A.mark.meridian ∧ ¬Commute x y)
    (kc : ∀ k : K.carrier, k ≠ 1 → ∀ x y : K.carrier, Commute x k → Commute y k → Commute x y)
    (kn : ¬Group.IsSolvable K.carrier)
    (ab : Group.Abelianization K.carrier ≃* RimSurgery.Cyclic)
    (pos : ab (Group.Abelianization.of K.mark.meridian) = Multiplicative.ofAdd 1)
    (ℓ : K.carrier) (ε : ℤˣ) (longitude : ℓ ∈ commutator K.carrier) :
    Surgery A K d := by
  let kernel := AxisRigidity.kernel_of_two_darts T hyp (central d).symm fixed e f endpoints bound
  let axis := AxisRigidity.axis_criterion T hyp A.mark.character A.mark.positive kernel tf alt
  have cond : Conditions (K := K.carrier) A.mark (A.pushOff d) (central d).symm := by
    obtain ⟨_, inj, _, transport⟩ := axis
    exact conditions_of_knot_facts A.mark (A.pushOff d) (central d).symm inj (fun p n hn g hg => (transport p n hn).1.le hg) hd hm kc kn
  exact hnnSurgery C pres A K (central d).symm cond ab pos ℓ ε longitude
    (S.reflects_hyperbolic tree (S.nonfolding distinct same cross) types A.mark.meridian central d hyp h mid)

end EmbeddedSurfaces.RecognizedTower
