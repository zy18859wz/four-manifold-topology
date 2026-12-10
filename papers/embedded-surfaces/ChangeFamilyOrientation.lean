import PhysicalHistoryLaurent
import EndpointChartCover
import Mathlib.Data.Fintype.Pigeonhole

/-! Choice of the orientation of an existentially constructed surface.
Every generator of its integral top homology gives the same group of
positive self-homeomorphisms. -/
noncomputable section
open Function Set Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry
variable {d : ℕ}
def ClosedOriented.reorient (S : ClosedOriented d) (o : Orientation d S.carrier) : ClosedOriented d := { S with orientation := o }
namespace Rim.History
def Embedded.reorient {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (s : Orientation 2 S.carrier) (x : Orientation 4 X.carrier) : Embedded (S.reorient s) (X.reorient x) :=
  ⟨B.map,B.smoothEmbedding,B.tube,B.forward,B.backward⟩
end Rim.History
end EmbeddedSurfaces.Geometry

namespace EmbeddedSurfaces.Geometry
variable {d : ℕ} (S : ClosedOriented d)

private theorem value_on_int {H : Type} [AddCommGroup H] [Module ℤ H]
    (o : ℤ ≃ₗ[ℤ] H) (z : ℤ) : o z=z • o 1 := by
  calc
    o z = o (z • (1:ℤ)) := congrArg o (by simp)
    _ = z • o 1 := o.toAddEquiv.toAddMonoidHom.map_zsmul z (1:ℤ)

/-- Preserving one integral fundamental generator is equivalent to acting
identically on all of top integral homology. -/
theorem preserves_all (f : S.carrier ≃ₜ S.carrier) :
    Preserves (X:=S) (Y:=S) f ↔ ∀ z : Homology d S.carrier,
      (integralHomology d).map (TopCat.ofHom (f : C(S.carrier,S.carrier))) z=z := by
  constructor
  · intro h z
    obtain ⟨k,rfl⟩:=S.orientation.surjective z
    have e := value_on_int S.orientation k
    rw [e]
    change _ = k • S.orientation 1
    simp only [map_zsmul]
    exact congrArg (k • ·) h
  · intro h; exact h _

theorem positive_reorient (o : Orientation d S.carrier) : positive (S.reorient o)=positive S := by
  ext f; exact (preserves_all (S.reorient o) f).trans (preserves_all S f).symm

/-- There are at most two integral generators. An infinite sequence of
choices of orientations therefore has an infinite constant subsequence. -/
theorem finite_orientations : Finite (Orientation d S.carrier) := by
  classical
  let code (o : Orientation d S.carrier) := S.orientation.symm (o 1)
  have unit (o : Orientation d S.carrier) : code o=1 ∨ code o= -1 := by
    let e := o.trans S.orientation.symm
    have h:=value_on_int e (e.symm 1)
    rw [e.apply_symm_apply] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [code,e,smul_eq_mul,mul_comm] using h.symm :
      code o * e.symm 1=1)
  let tag (o : Orientation d S.carrier) : Bool := decide (code o=1)
  apply Finite.of_injective tag
  intro a b same
  have co : code a=code b := by
    rcases unit a with p|p <;> rcases unit b with q|q <;> simp_all [tag]
  have one:=S.orientation.symm.injective co
  ext z; rw [value_on_int a z,value_on_int b z,one]

theorem constant_orientations (os : ℕ→Orientation d S.carrier) :
    ∃ o : Orientation d S.carrier,∃ seq : ℕ↪ℕ,∀r,os (seq r)=o := by
  letI:=finite_orientations S
  obtain ⟨o,h⟩:=Finite.exists_infinite_fiber os
  letI:=h
  let seq:=Infinite.natEmbedding (os ⁻¹' {o})
  exact ⟨o,seq.trans (Function.Embedding.subtype _),fun r=>(seq r).property⟩

namespace Rim.History
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B C : Embedded S X)
variable (s : Orientation 2 S.carrier) (x : Orientation 4 X.carrier)

/-- Actual pair symmetries and isotopies compare by equality of the
positive self-homeomorphism groups. -/
theorem Embedded.trivial_reorient (top : topExtendable B.surfaceIn=⊥) :
    topExtendable (B.reorient s x).surfaceIn=⊥ ∧ smoothExtendable (B.reorient s x).surfaceIn=⊥ := by
  have act (p : positive X × positive S) (h : ∀ z,p.1.val (B.map z)=B.map (p.2.val z)) :
      p.2 ∈ isotopicToOne (positive S) := (topExtendable_eq_bot_iff _).mp top p h
  have test (p : positive (X.reorient x) × positive (S.reorient s))
      (h : ∀ z,p.1.val (B.map z)=B.map (p.2.val z)) : p.2∈isotopicToOne (positive (S.reorient s)) := by
    revert p
    change ∀ p : positive (X.reorient x) × positive (S.reorient s),
      (∀ z,p.1.val (B.map z)=B.map (p.2.val z)) → p.2∈isotopicToOne (positive (S.reorient s))
    rw [positive_reorient X x,positive_reorient S s]
    exact act
  have ht : topExtendable (B.reorient s x).surfaceIn=⊥ := (topExtendable_eq_bot_iff _).mpr test
  exact ⟨ht, le_bot_iff.mp ((smoothExtendable_le_topExtendable _).trans ht.le)⟩

theorem Embedded.inequivalent_reorient (h : ¬TopologicallyEquivalent B.surfaceIn C.surfaceIn) :
    ¬TopologicallyEquivalent (B.reorient s x).surfaceIn (C.reorient s x).surfaceIn := by
  rintro ⟨a,b,hb,comm⟩
  have ha : a.val∈positive X := (positive_reorient X x) ▸ a.property
  have h' : b∈positive S := (positive_reorient S s) ▸ (show b∈positive (S.reorient s) from hb)
  exact h ⟨⟨a.val,ha⟩,b,h',comm⟩
end Rim.History
end EmbeddedSurfaces.Geometry
#print axioms EmbeddedSurfaces.Geometry.constant_orientations
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.trivial_reorient
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.inequivalent_reorient
