import SurfaceConcordance.SevenExteriorInputs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! A loop in the punctured dual sphere dies after any continuous map.
Free homotopies suffice. The argument keeps track of the basepoint motion. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open CategoryTheory Geometric

section
variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

def Kills (f : C(A,B)) : Prop := ∀ x g,FundamentalGroup.map f x g = 1

theorem Kills.pre (f : C(A,B)) {g : C(B,C)} (kg : Kills g) : Kills (g.comp f) := by
  intro x a
  have h : FundamentalGroup.map (g.comp f) x a = FundamentalGroup.map g (f x)
      (FundamentalGroup.map f x a) := by
    apply End.ext
    exact Path.Homotopic.Quotient.map_comp
  exact h.trans (kg _ _)

theorem Kills.using_space [SimplyConnectedSpace B] (f : C(A,B)) (g : C(B,C)) :
    Kills (g.comp f) := by
  apply Kills.pre
  intro x a
  rw [Subsingleton.elim a 1,map_one]

theorem Kills.homotopic {f g : C(A,B)} (h : f.Homotopic g) (kg : Kills g) : Kills f := by
  obtain ⟨H⟩ := h
  let e := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  intro x u
  have one : (FundamentalGroupoid.map g).map u.asHom = 𝟙 _ := congrArg End.asHom (kg x u)
  apply End.ext
  change (FundamentalGroupoid.map f).map u.asHom = 𝟙 _
  rw [← cancel_mono (e.app (FundamentalGroupoid.mk x)),e.naturality,one,Category.comp_id,Category.id_comp]

theorem move_basepoint (f : C(A,B)) (x y : A) (a : Path x y)
    (bij : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let b : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm (FundamentalGroupoid.fromPath ⟦a⟧)
  let F := FundamentalGroupoid.map f
  let u := b.conj
  let v := (F.mapIso b).conj
  have h (g : FundamentalGroup A x) :
      FundamentalGroup.map f y (u g) = v (FundamentalGroup.map f x g) := by
    apply End.ext
    change F.map (b.conj g).asHom = ((F.mapIso b).conj (F.mapEnd _ g)).asHom
    simp
  have eq : (FundamentalGroup.map f y : _ → _) ∘ u = v ∘ FundamentalGroup.map f x := funext h
  have both : Function.Bijective ((FundamentalGroup.map f y : _ → _) ∘ u) := by
    rw [eq]
    exact v.bijective.comp bij
  refine ⟨?_,both.surjective.of_comp⟩
  intro a b he
  obtain ⟨c,rfl⟩ := u.surjective a
  obtain ⟨d,rfl⟩ := u.surjective b
  exact congrArg u (both.injective he)
end

abbrev Round := ↥(Metric.sphere (0 : Euc 3) 1)

/-- The punctured *parameter* sphere, with the actual deleted point. -/
theorem punctured (x : Round) : ContractibleSpace (↥({x}ᶜ : Set Round)) := by
  let e := stereographic (norm_eq_of_mem_sphere x)
  have homeo : ↥({x}ᶜ : Set Round) ≃ₜ _ := e.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)
  exact homeo.contractibleSpace

end SurfaceConcordance.Exterior
