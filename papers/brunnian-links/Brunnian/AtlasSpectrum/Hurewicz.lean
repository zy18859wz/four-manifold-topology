module

public import Brunnian.AtlasSpectrum.Singular
public import Brunnian.Homology.Independence

/-!
# Naturality and uniqueness of the comparison

Transport of a degree-one Hurewicz comparison to an abstract manifold
commutes with all continuous maps and all changes of basing. For fixed
comparison data it is independent of the embedded model, even when
the models describe different atlases on the same space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function CategoryTheory Multiplicative

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {n m : ℕ} {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    (H : FirstHurewicz) {x y : E}

theorem hurewicz_change (c : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y)
    (v : Atlas.HOne E x) :
    P.hurewicz H y (c.conj.abelianizationCongr v) = P.hurewicz H x v := by
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ v
  obtain ⟨u,rfl⟩ := (P.basedLoops (P.basing x)).surjective g
  change P.hurewicz H y (Group.Abelianization.of (c.conj (P.basedLoops (P.basing x) u))) = _
  rw [← P.basedLoops_trans,P.hurewicz_basing,P.hurewicz_basing]

theorem hurewicz_natural (f : C(E,F)) (x : E) (v : Atlas.HOne E x) :
    singularMap f (P.hurewicz H x v).toAdd =
      (Q.hurewicz H (f x) (Group.Abelianization.map (FundamentalGroup.map f x) v)).toAdd := by
  let g : C(P.body.pts,Q.body.pts) := ⟨Q.identify.symm ∘ f ∘ P.identify,
    Q.identify.symm.continuous.comp (f.continuous.comp P.identify.continuous)⟩
  have eq (z : P.body.pts) : Q.identify (g z) = f (P.identify z) :=
    Q.identify.apply_symm_apply _
  let Fg := FundamentalGroupoid.map g
  let b : Fg.obj P.body.obj ≅ Q.body.obj :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath (g P.body.base) Q.body.base⟧
  let φ := b.conj.toMonoidHom.comp (Fg.mapEnd P.body.obj)
  have hφ : Realizes P.body Q.body Fg φ := ⟨b,fun _ => rfl⟩
  have hi : Induces P.body Q.body (P.express Q f) φ := by
    refine ⟨g,fun z => ?_,hφ⟩
    have h : P.point (P.identify z) = z.val := by simp [point]
    exact (P.express_apply Q f (P.identify z)).symm.trans (congrArg (P.express Q f) h)
  obtain ⟨w,rfl⟩ := (P.abIso x).surjective v
  rw [← P.abIso_square Q f hi (P.express_apply Q f),P.hurewicz_abIso,Q.hurewicz_abIso]
  exact (P.singIso_square Q f g eq _).symm.trans (congrArg Q.singIso (H.natural g φ hφ w))

theorem loop_action_id (x : E) :
    FundamentalGroup.map (ContinuousMap.id E) x = MonoidHom.id (FundamentalGroup E x) := by
  apply MonoidHom.ext
  intro a
  apply End.ext
  obtain ⟨a⟩ := a
  induction a using Quotient.inductionOn
  rfl

theorem hurewicz_unique {A' : Atlas m E} (R : Realization A') (x : E) :
    P.hurewicz H x = R.hurewicz H x := by
  apply MulEquiv.ext
  intro v
  have h := P.hurewicz_natural R H (ContinuousMap.id E) x v
  rw [singularMap_id,loop_action_id] at h
  change (P.hurewicz H x v).toAdd =
    (R.hurewicz H x (Group.Abelianization.map (MonoidHom.id (FundamentalGroup E x)) v)).toAdd at h
  rw [Group.Abelianization.map_id] at h
  exact congrArg ofAdd h

theorem native_action (M : Body n) (g : M.π) :
    (native M).basedLoops (x := M.base) (Iso.refl _) g = g := by
  refine (Iso.refl_conj _).trans ?_
  exact DFunLike.congr_fun (loop_action_id M.base) g

theorem hurewicz_native (M : Body n) (v : Group.Abelianization M.π) :
    (native M).hurewicz H M.base v = H.iso M v := by
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ v
  refine (congrArg ((native M).hurewicz H M.base ∘ Group.Abelianization.of)
    (native_action M g).symm).trans ?_
  exact ((native M).hurewicz_basing H (x := M.base) (Iso.refl _) g).trans
    (congrArg ofAdd (singularMap_id (H.iso M (Group.Abelianization.of g)).toAdd))

theorem hurewicz_signed {D : Atlas 4 E} (R : Realization D) (K : FirstHurewicz)
    (x : E) (v : Atlas.HOne E x) :
    Signed (R.hurewicz H x v) (R.hurewicz K x v) :=
  (H.signed K R.body ((R.abIso x).symm v)).map (AddEquiv.toMultiplicative R.singIso)

end Brunnian.Classifying.Realization
