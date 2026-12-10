import SeedEvenHomology
import EmbeddedSurfaces.Geometry.SeedPrimitivePeripheral
import EmbeddedSurfaces.Geometry.SeedOddSurfaceGroup
import EmbeddedSurfaces.Algebra.OddPageGenerators
import EmbeddedSurfaces.Geometry.SeedDiskSurgery

/-! Use the primitive exceptional boundary to account for the extra stable
letter in the odd presentation. The resulting H₁ rank bound is integral. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne
namespace EmbeddedSurfaces.Geometry.Seed
open PageBoundary ProductMarking PageCover
local notation "Z" => Multiplicative ℤ

private theorem homologyWithInteger {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {ι : Type} [Fintype ι] (f : FreeGroup ι →* Loops X x × Z) (onto : Surjective f) :
    ∃ u : (ι → ℤ) →ₗ[ℤ] Homology 1 X × ℤ, Surjective u := by
  let e : Additive (Group.Abelianization (FundamentalGroup X x)) ≃+ Homology 1 X :=
    hurewiczHomologyAddEquiv (X:=TopCat.of X) x
  let h := (e.toMultiplicativeRight.toMonoidHom.comp Group.Abelianization.of).comp
    (MulEquiv.inv' (FundamentalGroup X x)).symm.toMonoidHom
  have onto_h : Surjective h := e.toMultiplicativeRight.surjective.comp
    (QuotientGroup.mk_surjective.comp (MulEquiv.inv' _).symm.surjective)
  let m : (Loops X x × Z) →* Multiplicative (Homology 1 X × ℤ) := {
    toFun := fun v => .ofAdd ((h v.1).toAdd,v.2.toAdd)
    map_one' := by apply Multiplicative.toAdd.injective; exact Prod.ext (congrArg Multiplicative.toAdd h.map_one) rfl
    map_mul' := fun a b => by apply Multiplicative.toAdd.injective; exact Prod.ext (congrArg Multiplicative.toAdd (h.map_mul a.1 b.1)) rfl }
  have onto_m : Surjective m := by
    intro w
    obtain ⟨v,hv⟩ := onto_h (.ofAdd w.toAdd.1)
    exact ⟨(v,.ofAdd w.toAdd.2),congrArg Multiplicative.ofAdd (Prod.ext (congrArg Multiplicative.toAdd hv) rfl)⟩
  let F := m.comp f
  let A := Group.Abelianization.lift F
  have hA : Surjective A := by
    intro w
    obtain ⟨v,hv⟩ := (onto_m.comp onto) w
    exact ⟨Group.Abelianization.of v,hv⟩
  let T : FreeAbelianGroup ι →ₗ[ℤ] (Homology 1 X × ℤ) := A.toAdditive.toIntLinearMap
  exact ⟨T.comp (linearCoords ι).symm.toLinearMap,hA.comp (linearCoords ι).symm.surjective⟩

namespace Cycles
private theorem dropInteger {M : Type} [AddCommGroup M] [Module ℤ M]
    {ι : Type} [Fintype ι] (read₁ : M →ₗ[ℤ] (ι → ℤ)) (write₁ : (ι → ℤ) →ₗ[ℤ] M)
    (s : LeftInverse read₁ write₁) (u : ((ι ⊕ Unit) → ℤ) →ₗ[ℤ] M × ℤ) (onto : Surjective u) :
    Surjective write₁ := by
  let E := (LinearEquiv.sumArrowLequivProdArrow ι Unit ℤ ℤ).trans
    ((LinearEquiv.refl ℤ (ι → ℤ)).prodCongr (LinearEquiv.funUnique Unit ℤ ℤ))
  let k := u.comp E.symm.toLinearMap
  have sur : Surjective k := onto.comp E.symm.surjective
  let R := read₁.toAddMonoidHom.prodMap (AddMonoidHom.id ℤ)
  let W := write₁.toAddMonoidHom.prodMap (AddMonoidHom.id ℤ)
  have spl : LeftInverse R W := fun p => Prod.ext (s p.1) rfl
  let F := R.comp k.toAddMonoidHom
  have sr : Surjective F := by
    intro z
    obtain ⟨a,h⟩ := sur (W z)
    exact ⟨a,(congrArg R h).trans (spl z)⟩
  have inj := IsNoetherian.injective_of_surjective_endomorphism F.toIntLinearMap sr
  intro z
  obtain ⟨x,hx⟩ := sur (z,0)
  obtain ⟨y,hy⟩ := sur (W (R (z,0)))
  have e : x=y := inj (show R (k x)=R (k y) from hx ▸ hy ▸ (spl _).symm)
  exact ⟨read₁ z,congrArg Prod.fst (hy.symm.trans ((congrArg k e.symm).trans hx))⟩

/-- The primitive *geometric* exceptional boundary is the only extra input
needed for the upper bound in the odd double. -/
theorem odd_generation_of_peripheral (r : ℕ)
    (χ : Loops (Page (2*r+1)) (south _) →* Z)
    (d : (peripheral (oddRegions r) true).range) (hd : χ d=.ofAdd 1) :
    Surjective (write (2*r+1)) := by
  let E := oddHNN r
  obtain ⟨f,hf⟩ := OddDouble.generates_with_integer (peripheral (oddRegions r) false).range
    (peripheral (oddRegions r) true).range (pageFree _).symm χ d hd
  let J := E.symm.prodCongr (MulEquiv.refl Z)
  obtain ⟨u,hu⟩ := homologyWithInteger (J.toMonoidHom.comp f) (J.surjective.comp hf)
  exact dropInteger (read _) (write _) (split_rank _) u hu

/-- Full integral generation for the actual odd closed surface. -/
theorem odd_generation (r : ℕ) : Surjective (write (2*r+1)) := by
  obtain ⟨d,hm,hd⟩ := odd_primitive r
  exact odd_generation_of_peripheral r _ ⟨d,hm⟩ hd

/-- For every positive index the named seam and disk curves form a basis
of the entire first integral singular homology. -/
theorem generation (g : ℕ) (hg : 0<g) : Surjective (write g) := by
  by_cases h : g%2=0
  · obtain ⟨r,hr,e⟩ : ∃ r : ℕ, 0<r ∧ g=2*r := ⟨g/2,by omega,by omega⟩
    exact e ▸ even_generation r hr
  · have e : g=2*(g/2)+1 := by omega
    exact e ▸ odd_generation (g/2)

def firstHomology (g : ℕ) (hg : 0<g) : Homology 1 (surface g) ≃ₗ[ℤ] (Fin (2*g) → ℤ) := by
  let e : Index g ≃ Fin (2*g) := finSumFinEquiv.trans (finCongr (by omega))
  exact (LinearEquiv.ofBijective (write g) ⟨independent _,generation _ hg⟩).symm.trans
    (LinearEquiv.piCongrLeft ℤ (fun _ : Fin (2*g) => ℤ) e)

/-- The genus predicate used in the unchanged principal target, for any
choice of integral orientation on the same smooth surface. The homology
isomorphism itself requires no orientation input. -/
theorem hasGenus (g : ℕ) (hg : 0<g) (o : Orientation 2 (surface g)) :
    HasGenus (orientedSurface g o) g := ⟨firstHomology g hg⟩

end Cycles
end EmbeddedSurfaces.Geometry.Seed
#print axioms EmbeddedSurfaces.Geometry.Seed.Cycles.firstHomology
#print axioms EmbeddedSurfaces.Geometry.Seed.Cycles.hasGenus
