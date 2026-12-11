import SurfaceConcordance.KleinQuotient

/-! Gluing two compact Hausdorff spaces along a common compact subspace.
The cross-piece equality criterion is kept explicit for tracing individual bands. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set

structure Seam (A X Y : Type*) [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] where
  left : C(A,X)
  right : C(A,Y)
  injL : Function.Injective left
  injR : Function.Injective right

namespace Seam
variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (D : Seam A X Y)

def identifies : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ a, D.left a = x ∧ D.right a = y
  | .inr y, .inl x => ∃ a, D.left a = x ∧ D.right a = y

def relation : Setoid (X ⊕ Y) where
  r := D.identifies
  iseqv := {
    refl := by rintro (x|x) <;> rfl
    symm := by rintro (x|x) (y|y) h <;> simp only [identifies] at * <;> first | exact h | exact h.symm
    trans := by
      rintro (x|x) (y|y) (z|z) h k <;> simp only [identifies] at *
      · exact h.trans k
      · exact h.symm ▸ k
      · obtain ⟨a,rfl,rfl⟩ := h
        obtain ⟨b,rfl,e⟩ := k
        rw [D.injR e]
      · exact k ▸ h
      · exact k ▸ h
      · obtain ⟨a,rfl,rfl⟩ := h
        obtain ⟨b,e,rfl⟩ := k
        rw [D.injL e]
      · exact h.symm ▸ k
      · exact h.trans k }

abbrev Space := Quotient D.relation
def q (z : X ⊕ Y) : D.Space := Quotient.mk _ z
theorem onto : Function.Surjective D.q := Quotient.mk_surjective
theorem cont : Continuous D.q := continuous_quot_mk
def L : C(X,D.Space) := ⟨_, D.cont.comp continuous_inl⟩
def R : C(Y,D.Space) := ⟨_, D.cont.comp continuous_inr⟩
theorem inj_left : Function.Injective D.L := fun _ _ h => Quotient.exact h
theorem inj_right : Function.Injective D.R := fun _ _ h => Quotient.exact h
theorem cross (x y) : D.L x = D.R y ↔ ∃ a, D.left a = x ∧ D.right a = y :=
  Quotient.eq
theorem joined (a) : D.L (D.left a) = D.R (D.right a) :=
  (D.cross _ _).2 ⟨a,rfl,rfl⟩
theorem exhaust : range D.L ∪ range D.R = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨x|y,rfl⟩ := D.onto z
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨y,rfl⟩

instance path [Nonempty A] [PathConnectedSpace X] [PathConnectedSpace Y] :
    PathConnectedSpace D.Space := by
  obtain ⟨a⟩ := ‹Nonempty A›
  rw [pathConnectedSpace_iff_univ, ← D.exhaust]
  exact (isPathConnected_range D.L.continuous).union (isPathConnected_range D.R.continuous)
    ⟨_,⟨_,D.joined a⟩,⟨_,rfl⟩⟩

def descend {Z : Type*} [TopologicalSpace Z] (f : C(X,Z)) (g : C(Y,Z))
    (h : ∀ a, f (D.left a) = g (D.right a)) : C(D.Space,Z) :=
  ⟨Quotient.lift (Sum.elim f g) (by
    rintro (x|x) (y|y) e
    · change x = y at e
      rw [e]
    · obtain ⟨a,rfl,rfl⟩ := (D.cross _ _).mp (Quotient.sound e)
      exact h a
    · obtain ⟨a,rfl,rfl⟩ := (D.cross _ _).mp (Quotient.sound e).symm
      exact (h a).symm
    · change x = y at e
      rw [e]), continuous_quot_lift _ (f.continuous.sumElim g.continuous)⟩

variable [CompactSpace A] [T2Space X] [T2Space Y]
theorem closed_left : IsClosedMap D.L := by
  intro S hS
  change IsClosed ((D.L) '' S)
  rw [← (show IsQuotientMap D.q from isQuotientMap_quotient_mk').isClosed_preimage,
    isClosed_sum_iff]
  change IsClosed (D.L ⁻¹' (D.L '' S)) ∧ IsClosed (D.R ⁻¹' (D.L '' S))
  rw [preimage_image_eq _ D.inj_left]
  have h : D.R ⁻¹' (D.L '' S) = D.right '' (D.left ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨a,rfl,rfl⟩ := (D.cross x y).mp e
      exact ⟨a,hx,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,ha,D.joined a⟩
  rw [h]
  exact ⟨hS,((hS.preimage D.left.continuous).isCompact.image D.right.continuous).isClosed⟩

theorem closed_right : IsClosedMap D.R := by
  intro S hS
  rw [← (show IsQuotientMap D.q from isQuotientMap_quotient_mk').isClosed_preimage,
    isClosed_sum_iff]
  change IsClosed (D.L ⁻¹' (D.R '' S)) ∧ IsClosed (D.R ⁻¹' (D.R '' S))
  rw [preimage_image_eq _ D.inj_right]
  have h : D.L ⁻¹' (D.R '' S) = D.left '' (D.right ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨a,rfl,rfl⟩ := (D.cross x y).mp e.symm
      exact ⟨a,hy,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,ha,(D.joined a).symm⟩
  rw [h]
  exact ⟨((hS.preimage D.right.continuous).isCompact.image D.left.continuous).isClosed,hS⟩

theorem closed : IsClosedMap D.q := isClosedMap_sum.mpr ⟨D.closed_left,D.closed_right⟩

instance hausdorff [CompactSpace X] [CompactSpace Y] : T2Space D.Space := by
  constructor
  intro x y h
  have sing (z : D.Space) : IsClosed ({z} : Set D.Space) := by
    obtain ⟨u,rfl⟩ := D.onto z
    simpa only [image_singleton] using D.closed _ (isClosed_singleton (x:=u))
  obtain ⟨U,V,oU,oV,hU,hV,sep⟩ := normal_separation ((sing x).preimage D.cont)
    ((sing y).preimage D.cont) ((disjoint_singleton.mpr h).preimage D.q)
  refine ⟨(D.q '' Uᶜ)ᶜ,(D.q '' Vᶜ)ᶜ,(D.closed _ oU.isClosed_compl).isOpen_compl,
    (D.closed _ oV.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact hz (hU rfl)
  · rintro ⟨z,hz,rfl⟩
    exact hz (hV rfl)
  · rw [disjoint_left]
    intro z hz kz
    obtain ⟨w,rfl⟩ := D.onto z
    exact disjoint_left.mp sep (show w ∈ U from Classical.byContradiction fun nw => hz ⟨w,nw,rfl⟩)
      (Classical.byContradiction fun nw => kz ⟨w,nw,rfl⟩)

end Seam
end SurfaceConcordance.GraphBuild

