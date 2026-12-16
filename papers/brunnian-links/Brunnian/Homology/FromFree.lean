module

public import Brunnian.Homology.Basis

/-!
# Signs in the first homology of a meridionally free manifold

Once a geometric meridian basis has been found in the fundamental group,
all choices of individual meridians give bases after abelianization.
This step requires no duality theorem and works also in closed surgeries.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function

variable {ι G : Type} [Group G]

theorem Signed.change_generators (b : FreeGroup ι ≃* G) (y : ι → Group.Abelianization G)
    (h : ∀ i, Signed (y i) (Group.Abelianization.of (b (FreeGroup.of i)))) :
    ∃ e : Group.Abelianization (FreeGroup ι) ≃* Group.Abelianization G,
      ∀ i, e (Group.Abelianization.of (FreeGroup.of i)) = y i := by
  classical
  let t (i : ι) := y i = Group.Abelianization.of (b (FreeGroup.of i))
  let f := FreeGroup.lift (fun i => if t i then FreeGroup.of i else (FreeGroup.of i)⁻¹)
  have eq : f.comp f = MonoidHom.id (FreeGroup ι) := by
    ext i
    by_cases h : t i <;> simp [f,h]
  have k : Involutive f := fun x => DFunLike.congr_fun eq x
  let e := MulEquiv.ofBijective f k.bijective
  refine ⟨(e.trans b).abelianizationCongr,fun i => ?_⟩
  change Group.Abelianization.of (b (f (FreeGroup.of i))) = y i
  dsimp only [f]
  rw [FreeGroup.lift_apply_of]
  split
  · exact Eq.symm (by assumption : t i)
  · next u => rw [map_inv,map_inv]; exact ((h i).resolve_left u).symm

theorem MeridianBasis.abelian {M : Four} {u : ι → V → V}
    {b : FreeGroup ι ≃* M.π} (h : MeridianBasis M u b) : AbelianMeridians M u :=
  ⟨⟨_,h⟩,fun x hx => Signed.change_generators b (fun i => Group.Abelianization.of (x i))
    (fun i => (hx i).homology_signed (h i))⟩

theorem MeridianFormula.integral_basis {m : ℕ} {M : Four} {u : Fin m → V → V}
    {p : Fin m → ℕ} (h : MeridianFormula M u p) (H : FirstHurewicz) :
    IntegralMeridians M u := by
  obtain ⟨_,hb,_⟩ := h.1
  exact hb.abelian.integral H

end Brunnian
