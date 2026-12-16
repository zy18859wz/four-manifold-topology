module

public import Brunnian.AtlasSpectrum.Basings
public import Brunnian.Homology.Integral

/-!
# Singular first homology of the original topological spaces

The coefficient object is ℤ. The map used below is the image of the
given continuous map under Mathlib's singular homology functor.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function CategoryTheory Multiplicative

abbrev Singular (E : Type) [TopologicalSpace E] : Type :=
  (homologyOne.obj (TopCat.of E)).carrier

variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

def singularMap (f : C(E,F)) : Singular E →+ Singular F :=
  (homologyOne.map (TopCat.ofHom f)).hom

@[simp] theorem singularMap_id (v : Singular E) : singularMap (ContinuousMap.id E) v = v := by
  change (homologyOne.map (𝟙 (TopCat.of E))).hom v = _
  rw [homologyOne.map_id]
  rfl

theorem singularMap_comp (g : C(F,G)) (f : C(E,F)) (v : Singular E) :
    singularMap (g.comp f) v = singularMap g (singularMap f v) := by
  change (homologyOne.map (TopCat.ofHom f ≫ TopCat.ofHom g)).hom v = _
  rw [homologyOne.map_comp]
  rfl

theorem singularMap_square (i : C(E,F)) (j : C(F,G)) {X : Type} [TopologicalSpace X]
    (k : C(E,X)) (l : C(X,G)) (h : ∀ x, j (i x) = l (k x)) (v : Singular E) :
    singularMap j (singularMap i v) = singularMap l (singularMap k v) := by
  have eq : j.comp i = l.comp k := ContinuousMap.ext h
  rw [← singularMap_comp,eq,singularMap_comp]

def singularEquiv (e : E ≃ₜ F) : Singular E ≃+ Singular F := by
  let f : C(E,F) := ⟨e,e.continuous⟩
  let g : C(F,E) := ⟨e.symm,e.symm.continuous⟩
  refine AddEquiv.mk' ⟨singularMap f,singularMap g,?_,?_⟩ (map_add (singularMap f))
  · have h : g.comp f = ContinuousMap.id E := ContinuousMap.ext e.symm_apply_apply
    intro v
    rw [← singularMap_comp,h,singularMap_id]
  · have h : f.comp g = ContinuousMap.id F := ContinuousMap.ext e.apply_symm_apply
    intro v
    rw [← singularMap_comp,h,singularMap_id]

namespace Realization

variable {n m : ℕ} {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)

def singIso : P.body.H₁ ≃+ Singular E := singularEquiv P.identify

theorem singIso_square (f : C(E,F)) (g : C(P.body.pts,Q.body.pts))
    (h : ∀ z, Q.identify (g z) = f (P.identify z)) (v : P.body.H₁) :
    Q.singIso (integralMap g v) = singularMap f (P.singIso v) :=
  singularMap_square g ⟨Q.identify,Q.identify.continuous⟩
    ⟨P.identify,P.identify.continuous⟩ f h v

theorem singIso_embedding (f : C(E,F)) (i : Emb P.body Q.body)
    (h : ∀ z, i.f (P.point z) = Q.point (f z)) (v : P.body.H₁) :
    Q.singIso (i.integral v) = singularMap f (P.singIso v) := by
  apply P.singIso_square Q f i.emb.map _ v
  intro z
  apply Q.inj
  have e (w : P.body.pts) : P.point (P.identify w) = w.val := by simp [point]
  have k (w : Q.body.pts) : Q.point (Q.identify w) = w.val := by simp [point]
  rw [k,← h,e]
  rfl

/-- Natural comparison with the abelianized fundamental group at x. -/
def hurewicz (H : FirstHurewicz) (x : E) : Atlas.HOne E x ≃* Multiplicative (Singular E) :=
  ((P.abIso x).symm.trans (H.iso P.body)).trans (AddEquiv.toMultiplicative P.singIso)

theorem hurewicz_abIso (H : FirstHurewicz) (x : E) (v : Group.Abelianization P.body.π) :
    P.hurewicz H x (P.abIso x v) = ofAdd (P.singIso (H.iso P.body v).toAdd) := by
  rw [hurewicz,MulEquiv.trans_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rfl

theorem hurewicz_basing (H : FirstHurewicz) {x : E} (a : P.Basing x) (g : P.body.π) :
    P.hurewicz H x (Group.Abelianization.of (P.basedLoops a g)) =
      ofAdd (P.singIso (H.iso P.body (Group.Abelianization.of g)).toAdd) := by
  rw [← P.abIso_of a,P.hurewicz_abIso]

end Realization
end Brunnian.Classifying
