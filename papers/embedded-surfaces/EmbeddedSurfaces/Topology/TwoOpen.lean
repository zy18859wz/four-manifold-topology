import OAI.AlgebraicTopology.VanKampen.UniversalProperty
import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Based van Kampen for a two-open cover, in traversal order. -/

noncomputable section
namespace EmbeddedSurfaces.TwoOpen

open OAI.AlgebraicTopology.VanKampen Amalgam

variable {X : Type*} [TopologicalSpace X]

/-- Present a two-open cover with a common basepoint as a one-edge star. -/
def basedCover (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : U ∪ V = Set.univ) (x : ↥(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)] :
    StarCover Unit Unit X where
  U := U
  V _ := V
  E _ _ := U ∩ V
  center := ⟨x, x.property.1⟩
  sideBasepoint _ := ⟨x, x.property.2⟩
  overlapBasepoint _ _ := x
  overlap_subset_left _ _ := Set.inter_subset_left
  overlap_subset_right _ _ := Set.inter_subset_right
  common hx hy := ⟨(), hx, hy⟩
  cover y := by
    have h : y ∈ U ∪ V := cover ▸ Set.mem_univ y
    exact h.imp_right fun hy => ⟨(), hy⟩
  disjoint_sides := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  disjoint_overlaps _ := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  openU := hu
  openV _ := hv
  openE _ _ := hu.inter hv
  connU := inferInstance
  connV _ := inferInstance
  connE _ _ := inferInstance
  preferred := ()
  leftPath _ _ := .refl _
  rightPath _ _ := .refl _

variable (P : StarCover Unit Unit X)

abbrev Pushout := GroupPushout (P.left () ()) (P.right () ())

private theorem stable (i j : Unit) : P.stableLetter i j = 1 :=
  Subsingleton.elim j P.preferred ▸ P.stableLetter_preferred i

/-- The homomorphism induced by the inclusions of the two actual open pieces. -/
def fromPushout : Pushout P →* Loops X P.basepoint :=
  lift _ _ P.fromU (P.fromV ()) (MonoidHom.ext fun c => by
    simpa [stable] using P.compat () () c)

private theorem lifting :
    ∃ φ : Loops X P.basepoint →* Pushout P,
      φ.comp P.fromU = left _ _ ∧ φ.comp (P.fromV ()) = right _ _ := by
  have h : P.Compatible (left (P.left () ()) (P.right () ())) (fun i => match i with | () => right _ _) (fun _ _ => 1) := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ c
    simpa using edge_identification (P.left () ()) (P.right () ()) c
  obtain ⟨φ, ⟨hu, hv, _⟩, _⟩ := P.mapping h
  exact ⟨φ, hu, hv ()⟩

/-- The fundamental group of a two-open cover is the pushout of the two
inclusion homomorphisms on the based fundamental group of the overlap. -/
def pushoutEquiv : Pushout P ≃* Loops X P.basepoint := by
  let φ := (lifting P).choose
  obtain ⟨hu, hv⟩ := (lifting P).choose_spec
  change φ.comp P.fromU = _ at hu
  change φ.comp (P.fromV ()) = _ at hv
  have hl : (φ.comp (fromPushout P)) = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false =>
      ext x
      change φ (fromPushout P (left _ _ x)) = left _ _ x
      simpa [fromPushout] using DFunLike.congr_fun hu x
    | true =>
      ext x
      change φ (fromPushout P (right _ _ x)) = right _ _ x
      simpa [fromPushout] using DFunLike.congr_fun hv x
  have hr : (fromPushout P).comp φ = MonoidHom.id _ := by
    apply P.unique_lift
    · rw [MonoidHom.comp_assoc, hu]; ext x; simp [fromPushout]
    · rintro ⟨⟩; rw [MonoidHom.comp_assoc, hv]; ext x; simp [fromPushout]
    · intro i j; simp [stable]
  exact { fromPushout P with
    invFun := φ
    left_inv := DFunLike.congr_fun hl
    right_inv := DFunLike.congr_fun hr }

/-- Gluing a simply connected piece along a simply connected overlap leaves
the based fundamental group unchanged by the actual inclusion. -/
theorem inclusion_bijective [SimplyConnectedSpace (P.V ())] [SimplyConnectedSpace (P.E () ())] :
    Function.Bijective P.fromU := by
  have h : P.Compatible (MonoidHom.id P.CenterGroup) (fun _ => 1) (fun _ _ => 1) := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ z
    rw [Subsingleton.elim z 1]
    simp
  obtain ⟨r, ⟨hr, _, _⟩, _⟩ := P.mapping h
  have hh : P.fromU.comp r = MonoidHom.id _ := by
    apply P.unique_lift
    · simp [MonoidHom.comp_assoc, hr]
    · rintro ⟨⟩; ext z; rw [Subsingleton.elim z 1]; simp
    · intro i j; simp [stable]
  exact ⟨(show Function.LeftInverse r P.fromU from DFunLike.congr_fun hr).injective,
    (show Function.RightInverse r P.fromU from DFunLike.congr_fun hh).surjective⟩

end EmbeddedSurfaces.TwoOpen
