module

public import Formal.PathModel

@[expose] public section
noncomputable section
namespace Niu

namespace Paths
open Set FundamentalGroup
open Path.Homotopic.Quotient

variable {M : Type} [TopologicalSpace M] {q : M}

/-- With Mathlib multiplication, prefixing by the inverse loop gives
a left deck action. -/
def prefixBy (g : FundamentalGroup M q) (a : Point q) : Point q :=
  ⟨a.pt, (toPath (g⁻¹)).trans a.cls⟩

theorem one_prefix (a : Point q) : prefixBy 1 a = a := by
  unfold prefixBy
  rw [inv_one, show toPath (1 : FundamentalGroup M q) =
    Path.Homotopic.Quotient.refl q from rfl, refl_trans]

theorem mul_prefix (g h : FundamentalGroup M q) (a : Point q) :
    prefixBy (g*h) a = prefixBy g (prefixBy h a) := by
  unfold prefixBy
  rw [mul_inv_rev]
  exact congrArg (Point.mk a.pt) (trans_assoc (toPath g⁻¹) (toPath h⁻¹) a.cls)

theorem prefix_continuous (g : FundamentalGroup M q) : Continuous (prefixBy g) := by
  apply continuous_def.mpr
  intro S hS
  apply (open_iff _).mpr
  intro a ha
  obtain ⟨U,ho,hx,hu⟩ := (open_iff _).mp hS (prefixBy g a) ha
  refine ⟨U,ho,hx,?_⟩
  rintro b ⟨p,hp,he⟩
  apply hu
  refine ⟨p,hp,?_⟩
  change ((toPath g⁻¹).trans a.cls).trans ⟦p⟧ = (toPath g⁻¹).trans b.cls
  exact (trans_assoc _ _ (⟦p⟧ : Path.Homotopic.Quotient a.pt b.pt)).trans
    (congrArg ((toPath g⁻¹).trans ·) he)

def translate (g : FundamentalGroup M q) : Point q ≃ₜ Point q where
  toFun := prefixBy g
  invFun := prefixBy g⁻¹
  left_inv a := by rw [← mul_prefix,inv_mul_cancel,one_prefix]
  right_inv a := by rw [← mul_prefix,mul_inv_cancel,one_prefix]
  continuous_toFun := prefix_continuous _
  continuous_invFun := prefix_continuous _

def action (q : M) : FundamentalGroup M q →* (Point q ≃ₜ Point q) :=
  MonoidHom.mk' translate (fun g h => Homeomorph.ext (mul_prefix g h))

theorem fibers (a b : Point q) : a.pt = b.pt ↔ ∃ g, action q g a = b := by
  constructor
  · rcases a with ⟨x,r⟩
    rcases b with ⟨y,s⟩
    change x = y → _
    rintro rfl
    let h := fromPath (s.trans r.symm)
    refine ⟨h⁻¹, ?_⟩
    change Point.mk x ((toPath (h⁻¹)⁻¹).trans r) = Point.mk x s
    rw [inv_inv]
    change Point.mk x ((s.trans r.symm).trans r) = _
    rw [trans_assoc,symm_trans,trans_refl]
  · rintro ⟨g,rfl⟩
    rfl

theorem free (g : FundamentalGroup M q) (a : Point q) (h : action q g a = a) : g = 1 := by
  rcases a with ⟨x,r⟩
  change Point.mk x ((toPath g⁻¹).trans r) = Point.mk x r at h
  have he : (toPath g⁻¹).trans r = r := eq_of_heq (Point.mk.inj h).2
  have ee := congrArg (fun p : Path.Homotopic.Quotient q x => p.trans r.symm) he
  rw [trans_assoc,trans_symm,trans_refl] at ee
  exact inv_eq_one.mp (congrArg fromPath ee)

theorem action_origin (l : Path q q) :
    action q (fromPath ⟦l⟧)⁻¹ (origin q) = (⟨q,⟦l⟧⟩ : Point q) := by
  change Point.mk q ((toPath ((fromPath ⟦l⟧)⁻¹)⁻¹).trans
    (Path.Homotopic.Quotient.refl q)) = _
  rw [inv_inv,trans_refl]

end Paths
end Niu
