import SeedHomology
import EmbeddedSurfaces.Geometry.SeedEvenSurfaceGroup
import EmbeddedSurfaces.Geometry.SeedPageWords
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.RingTheory.Noetherian.Orzech

/-! Full generation of integral first homology of the positive even seed.
The actual surface is a double of two g-generated page groups. The geometric
split Z^{2g} already detected by the seam and disk curves leaves no kernel. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne
namespace EmbeddedSurfaces.Geometry.Seed
open PageBoundary ProductMarking PageCover Amalgam

def pageFree (g : ℕ) : Loops (Page g) (south g) ≃* FreeGroup (Fin g) := by
  let q : DiskDual.cutSet g := Classical.choice (inferInstance : Nonempty (DiskDual.cutSet g))
  let b := PageWords.projected (actual g) q.val
  let a := PathConnectedSpace.somePath (south g) ((actual g q.val).1)
  exact (Based.equivalence (Homeomorph.refl _) (.mk a)).symm.trans (b.symm.trans (DiskDual.freeBasis q))

private theorem generatedDouble {ι H U : Type} [Group U] [Group H] (edge : H →* U)
    (b : FreeGroup ι ≃* U) :
    ∃ f : FreeGroup (ι ⊕ ι) →* GroupPushout edge edge, Surjective f := by
  let L := (left edge edge).comp b.toMonoidHom
  let R := (right edge edge).comp b.toMonoidHom
  let f := FreeGroup.lift (Sum.elim (fun i => L (FreeGroup.of i)) (fun i => R (FreeGroup.of i)))
  have hL : f.comp (FreeGroup.map Sum.inl) = L := by ext i; simp [f]
  have hR : f.comp (FreeGroup.map Sum.inr) = R := by ext i; simp [f]
  have left_mem (u : U) : left edge edge u ∈ f.range :=
    ⟨FreeGroup.map Sum.inl (b.symm u),(DFunLike.congr_fun hL _).trans
      (congrArg (left edge edge) (b.apply_symm_apply u))⟩
  have right_mem (u : U) : right edge edge u ∈ f.range :=
    ⟨FreeGroup.map Sum.inr (b.symm u),(DFunLike.congr_fun hR _).trans
      (congrArg (right edge edge) (b.apply_symm_apply u))⟩
  refine ⟨f,fun x => Monoid.PushoutI.induction_on (motive:=fun y => y ∈ f.range) x ?_ ?_ ?_⟩
  · rintro (_|_) u
    · exact left_mem u
    · exact right_mem u
  · intro h
    rw [← Monoid.PushoutI.of_comp_eq_base false]
    exact left_mem (edge h)
  · exact fun _ _ => f.range.mul_mem

def linearCoords (ι : Type) [Fintype ι] :
    FreeAbelianGroup ι ≃ₗ[ℤ] (ι → ℤ) :=
  (FreeAbelianGroup.equivFinsupp ι).toIntLinearEquiv.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ ι)

private theorem h1FromGenerators {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {ι : Type} [Fintype ι] (f : FreeGroup ι →* Loops X x) (onto : Surjective f) :
    ∃ u : (ι → ℤ) →ₗ[ℤ] Homology 1 X, Surjective u := by
  let k := (MulEquiv.inv' (FundamentalGroup X x)).symm.toMonoidHom.comp f
  have hk : Surjective k := (MulEquiv.inv' (FundamentalGroup X x)).symm.surjective.comp onto
  let A := Group.Abelianization.map k
  have hA : Surjective A := by
    intro v
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨w,rfl⟩ := hk y
    exact ⟨Group.Abelianization.of w,Group.Abelianization.map_of k w⟩
  let l : FreeAbelianGroup ι →ₗ[ℤ] Additive (Group.Abelianization (FundamentalGroup X x)) :=
    A.toAdditive.toIntLinearMap
  let h : Additive (Group.Abelianization (FundamentalGroup X x)) ≃ₗ[ℤ] Homology 1 X := (hurewiczHomologyAddEquiv (X:=TopCat.of X) x).toIntLinearEquiv
  exact ⟨(h.toLinearMap.comp l).comp (linearCoords ι).symm.toLinearMap,
    h.surjective.comp (hA.comp (linearCoords ι).symm.surjective)⟩

namespace Cycles
/-- The old explicit 2g geometric cycles generate integral first singular
homology for every positive even g. -/
theorem even_generation (r : ℕ) (hr : 0<r) : Surjective (write (2*r)) := by
  let E := evenDouble r hr
  obtain ⟨f,hf⟩ := generatedDouble (peripheral (evenRegions r hr) ()) (pageFree (2*r)).symm
  obtain ⟨k,hk⟩ := h1FromGenerators (E.symm.toMonoidHom.comp f) (E.symm.surjective.comp hf)
  let R := read (2*r)
  have hrw := split_rank (2*r)
  have inj := IsNoetherian.injective_of_surjective_endomorphism (R.comp k) (hrw.surjective.comp hk)
  intro y
  obtain ⟨u,hu⟩ := hk y
  obtain ⟨v,hv⟩ := hk (write _ (R y))
  refine ⟨R y,?_⟩
  have e : u=v := inj (show R (k u)=R (k v) from hu ▸ hv ▸ (hrw (R y)).symm)
  exact hv.symm.trans ((congrArg k e.symm).trans hu)

/-- Integral homology with its named geometric basis. -/
def evenH1 (r : ℕ) (hr : 0<r) :
    Homology 1 (surface (2*r)) ≃ₗ[ℤ] (Index (2*r) → ℤ) :=
  (LinearEquiv.ofBijective (write _) ⟨independent _,even_generation r hr⟩).symm

end Cycles
end EmbeddedSurfaces.Geometry.Seed
#print axioms EmbeddedSurfaces.Geometry.Seed.Cycles.even_generation
#print axioms EmbeddedSurfaces.Geometry.Seed.Cycles.evenH1
