module

public import Brunnian.Branched.Local

/-!
# Transport of the covering subgroup

Moving along a whisker transports the marked subgroup to the stabilizer
of the transported point. Conversely the endpoint of a lifted whisker
determines its coset. These statements use Mathlib's actual path lifting.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set
open FundamentalGroup FundamentalGroupoid

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    (p : C(E,Y)) (hp : IsCoveringMap p)
    {x y z : Y} {u : E}
include hp

theorem travel_comp (α : mk x ⟶ mk y) (β : mk y ⟶ mk z) (t : p ⁻¹' {x}) :
    hp.monodromy (α ≫ β) t = hp.monodromy β (hp.monodromy α t) :=
  hp.monodromy_trans_apply _ _ _

theorem travel_self (t : p ⁻¹' {x}) : hp.monodromy (𝟙 (mk x)) t = t :=
  congrFun hp.monodromy_refl _

theorem travel_conj (e : mk x ≅ mk y) (g : FundamentalGroup Y x) (t : p ⁻¹' {x}) :
    hp.monodromy (e.conj g).asHom (hp.monodromy e.hom t) =
      hp.monodromy e.hom (hp.monodromy g.asHom t) := by
  rw [Iso.conj_apply_asHom,← travel_comp,← Category.assoc,e.hom_inv_id,Category.id_comp,
    travel_comp]

theorem marked_image (e : mk (p u) ≅ mk y)
    {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (g : FundamentalGroup Y y) :
    g ∈ ψ.range ↔ hp.monodromy g.asHom (hp.monodromy e.hom ⟨u,rfl⟩) =
      hp.monodromy e.hom ⟨u,rfl⟩ := by
  obtain ⟨b,rfl⟩ := e.conj.surjective g
  rw [travel_conj,(hp.monodromy_bijective _).1.eq_iff,← pointed_image]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,e.conj.injective ((hψ w).trans hw)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,(hψ w).symm⟩

theorem image_at (t : p ⁻¹' {y}) (g : FundamentalGroup Y y) :
    g ∈ (FundamentalGroup.mapOfEq p (show p t.val = y from t.property)).range ↔
      hp.monodromy g.asHom t = t := by
  obtain ⟨v,hv⟩ := t
  change p v = y at hv
  subst y
  refine Iff.trans ?_ (pointed_image p hp v g)
  have he : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
    apply MonoidHom.ext
    intro w
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [he]

omit hp in
def loopIso (g : FundamentalGroup Y y) : mk y ≅ mk y :=
  (Groupoid.isoEquivHom _ _).symm g.asHom

theorem travel_coset (t : p ⁻¹' {y}) (a b : FundamentalGroup Y y) :
    hp.monodromy (loopIso a).inv t = hp.monodromy (loopIso b).inv t ↔
      hp.monodromy (a*b⁻¹).asHom t = t := by
  rw [← (hp.monodromy_bijective (loopIso a).hom).1.eq_iff,
    ← travel_comp,← travel_comp,Iso.inv_hom_id,travel_self,eq_comm]
  rfl

end Brunnian.Branched
