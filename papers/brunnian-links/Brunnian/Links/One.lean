module

public import Brunnian.Links.Normal
public import Brunnian.Links.UnlinkExterior
public import Brunnian.Partner.SphereUnit
public import Brunnian.Background.Products

/-!
# Surgery on a single sphere

The one-component case of recognition does not require a meridional
marking. The group of a product surgery is cyclic. Normal generation
forces any chosen meridian, with either sign, to be a free basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

theorem isJ_one {M : Four} (H : Basis.GluingInputs)
    (B : Nonempty Basis.ProductModel) (c : M.Closed) :
    IsJ 1 M ↔ Diffeomorphic M.pts product13 := by
  obtain ⟨P⟩ := B
  constructor
  · rintro ⟨_,Z,_,h,⟨d⟩⟩
    have m : ManifoldDim 4 product13 := P.pts ▸ P.P.manifold
    exact (d.eliminate_right H.puncture H.attach m M.manifold
      (Diffeomorphic.symm h) (by rw [Basis.closed_int c]; exact d.inr.maps)).symm
  · intro e
    obtain ⟨S,hS,cs,p⟩ := standard_sphere_unit P.P P.closed
    have y : WithHandles 1 (sphere 4) P.P.pts :=
      ⟨S,cs,by rw [hS]; exact Diffeomorphic.refl _,by rw [← P.pts]; exact p⟩
    exact ⟨c,y.post (by rw [P.pts]; exact e.symm)⟩

namespace LinkData
variable {ι : Type} [Unique ι] (D : LinkData ι)

theorem any_basis_of_cyclic (h₂ : SimplyConnectedSpace ↥(sphere 2))
    (h₄ : SimplyConnectedSpace ↥(sphere 4)) (p : ExcisionInputs)
    (e : D.X.π ≃* Zed) {x : ι → D.X.π} (hx : ∀ i, Meridian D.X (D.u i) (x i)) :
    ∃ b : FreeGroup ι ≃* D.X.π, ∀ i, b (FreeGroup.of i) = x i := by
  have a := D.normal_generation p (standard_caps h₂) h₄ hx
  exact ⟨MulEquiv.ofBijective _ (normal_lift e x a),fun _ => FreeGroup.lift_apply_of⟩

theorem single_surgery (P : RecognitionInputs) (h₂ : SimplyConnectedSpace ↥(sphere 2))
    (h₄ : SimplyConnectedSpace ↥(sphere 4)) (p : ExcisionInputs) :
    Spanned D.L (sphere 4) ↔ Diffeomorphic D.Y.pts product13 := by
  have q := isJ_one P.basis.gluing P.basis.position.product D.closed
  have card : Nat.card ι = 1 := Nat.card_unique
  refine ⟨fun h => q.mp (card ▸ (D.standard P h).1),fun h => ?_⟩
  obtain ⟨B⟩ := P.basis.position.product
  obtain ⟨i,bi,_⟩ := D.in_surgery P.basis.surgery P.std
  obtain ⟨j,_,bj⟩ := Emb.of_diffeomorphic D.Y B.P (by rw [B.pts]; exact h)
  let e := (i.equiv bi).trans ((j.equiv bj).trans B.e.symm)
  obtain ⟨x,m⟩ := D.meridians_exist h₂
  obtain ⟨b,t⟩ := D.any_basis_of_cyclic h₂ h₄ p e m
  have hb : D.HasBasis := ⟨b,fun k => by rw [t]; exact m k⟩
  exact (D.recognition P hb).mpr (by rw [card]; exact q.mpr h)

end LinkData
end Brunnian
