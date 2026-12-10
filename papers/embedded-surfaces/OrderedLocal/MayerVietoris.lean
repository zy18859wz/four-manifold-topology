import EmbeddedSurfaces.Geometry.Targets
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

/-! A signed lift formula for the topological Mayer–Vietoris morphism on a cycle split
between the two members of an ordered open cover. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open EmbeddedSurfaces.Geometry
open TauCeti
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace IndependentOrientation
namespace MV

private abbrev coeff := ModuleCat.of ℤ ℤ
abbrev push {X Y : TopCat.{0}} (f : X ⟶ Y) := (singularChains ℤ).map f

/-- Starting with an ordinary cycle in the union, the boundary of its first summand gives
the reduced connecting image, as detected by the reduced inclusion in the intersection. -/
theorem split_boundary {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ)
    (z : (chains X).cycles (k+1)) (c : (chains ↥(U ∩ V)).cycles k)
    (a : (chains U).X (k+1)) (b : (chains V).X (k+1))
    (hsum : (push (TopCat.ofHom (ContinuousMap.subtypeVal U))).f (k+1) a +
        (push (TopCat.ofHom (ContinuousMap.subtypeVal V))).f (k+1) b =
        (chains X).iCycles (k+1) z)
    (ha : (chains U).d (k+1) k a =
      (push (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V))))).f k
        ((chains ↥(U ∩ V)).iCycles k c))
    (hb : (chains V).d (k+1) k b =
      -(push (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U))))).f k
        ((chains ↥(U ∩ V)).iCycles k c)) :
    (reducedSingularHomologyι coeff k).app (TopCat.of ↥(U ∩ V))
      (TopCat.reducedMayerVietorisδ coeff hU hV hUV k ((chains X).homologyπ (k+1) z)) =
      (chains ↥(U ∩ V)).homologyπ k c := by
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V
  let S := (sq.map ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj coeff)).shortComplex
  let hS : S.ShortExact := SSet.shortExact_mayerVietorisShortComplex coeff sq
  let A := chains U
  let B := chains V
  let l : A ⟶ S.X₂ := biprod.inl
  let r : B ⟶ S.X₂ := biprod.inr
  let t := push (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
  let v := push (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
  let lift := l.f (k+1) a + r.f (k+1) b
  have hf : S.f = t ≫ l - v ≫ r := by
    change biprod.lift t (-v) = t ≫ l - v ≫ r
    rw [biprod.lift_eq, Preadditive.neg_comp, sub_eq_add_neg]
    rfl
  have hd : (S.f.f k).hom ((S.X₁.iCycles k).hom c) = (S.X₂.d (k+1) k).hom lift := by
    rw [hf]
    change (l.f k) (t.f k ((chains _).iCycles k c)) -
      (r.f k) (v.f k ((chains _).iCycles k c)) = _
    dsimp only [lift]
    rw [map_add, Hom.comm_apply, Hom.comm_apply]
    change _ = l.f k ((chains U).d (k+1) k a) + r.f k ((chains V).d (k+1) k b)
    rw [ha, hb, map_neg, sub_eq_add_neg]
  let x := S.g.f (k+1) lift
  have hx : S.X₃.d (k+1) k x = 0 := by
    rw [show x = _ from rfl, Hom.comm_apply, ← hd, ← ModuleCat.comp_apply, ← comp_f, S.zero]
    rfl
  let w := S.X₃.moduleCatCyclesMk x k (by simp) hx
  have hw : S.X₃.iCycles (k+1) w = x := iCycles_moduleCatCyclesMk ..
  let j : S.X₃ ⟶ chains X := SSet.chainComplexMap (X.smallSingularSubcomplex ![U,V]).ι coeff
  have hleft : l ≫ S.g ≫ j = push (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by
    change biprod.inl ≫ biprod.desc _ _ ≫ _ = _
    rw [biprod.inl_desc_assoc, ← Functor.map_comp, TopCat.toSmallSingularSubcomplex_ι]
    rfl
  have hright : r ≫ S.g ≫ j = push (TopCat.ofHom (ContinuousMap.subtypeVal V)) := by
    change biprod.inr ≫ biprod.desc _ _ ≫ _ = _
    rw [biprod.inr_desc_assoc, ← Functor.map_comp, TopCat.toSmallSingularSubcomplex_ι]
    rfl
  have hzx : cyclesMap j (k+1) w = z := by
    apply (chains X).moduleCat_iCycles_injective
    rw [moduleCat_iCycles_cyclesMap_apply, hw]
    simp only [x, lift, map_add, ← ModuleCat.comp_apply, ← comp_f, Category.assoc, hleft, hright]
    exact hsum
  have hz : SSet.homologyMap (X.smallSingularSubcomplex ![U,V]).ι coeff (k+1)
      (S.X₃.homologyπ (k+1) w) = (chains X).homologyπ (k+1) z := by
    change homologyMap j (k+1) _ = _
    rw [moduleCat_homologyMap_homologyπ, hzx]
  rw [← hz, ← ModuleCat.comp_apply, TopCat.reducedMayerVietorisδ_comp_ι,
    ← ModuleCat.comp_apply, TopCat.homologyMap_ι_comp_mayerVietorisδ coeff hU hV hUV (k+1) k rfl]
  exact hS.moduleCat_δ_homologyπ (k+1) k rfl w lift hw.symm c hd

end MV
end IndependentOrientation
