module

public import Brunnian.Euclidean.Charts
public import Brunnian.Euclidean.Meridians
public import Brunnian.AtlasSpectrum.Faces
public import Brunnian.Homology.Basis

/-!
# Singular meridians from smooth normal circles

A meridian class is defined without a choice of tube, realization or
Hurewicz isomorphism. It is the singular class of a smooth geometric
meridian up to sign. It coincides with the class obtained from the
homology of the product face, with arbitrary choices of whiskers.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CategoryTheory Multiplicative Classifying

namespace Classifying.Realization
variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E}
    (P : Realization A) (H : FirstHurewicz) {x : E}

theorem return_hurewicz (a : FundamentalGroupoid.mk (P.identify.symm x) ≅ P.body.obj)
    (μ : FundamentalGroup E x) :
    P.singIso.symm (P.hurewicz H x (Group.Abelianization.of μ)).toAdd =
      (H.iso P.body (Group.Abelianization.of
        (a.conj (Appendix.induced P.identify.symm x μ)))).toAdd := by
  let Q := native P.body
  let f : C(E,P.body.pts) := ⟨P.identify.symm,P.identify.symm.continuous⟩
  have h := P.hurewicz_natural Q H f x (Group.Abelianization.of μ)
  have k := Q.hurewicz_change H a
    (Group.Abelianization.of (Appendix.induced P.identify.symm x μ))
  refine h.trans (congrArg toAdd (k.symm.trans ?_))
  exact hurewicz_native H P.body _

theorem return_iff (a : FundamentalGroupoid.mk (P.identify.symm x) ≅ P.body.obj)
    (μ : FundamentalGroup E x) (v : Singular E) :
    LoopClass μ v ↔ Signed (ofAdd (P.singIso.symm v))
      (H.iso P.body (Group.Abelianization.of
        (a.conj (Appendix.induced P.identify.symm x μ)))) := by
  let q := AddEquiv.toMultiplicative P.singIso.symm
  have eq : q (P.hurewicz H x (Group.Abelianization.of μ)) =
      H.iso P.body (Group.Abelianization.of
        (a.conj (Appendix.induced P.identify.symm x μ))) :=
    congrArg ofAdd (P.return_hurewicz H a μ)
  rw [P.loopClass_iff H,← eq]
  exact (Signed.map_iff q).symm

end Classifying.Realization

theorem Meridian.face_iff {M : Four} {u : V → V} {x : M.π} (h : Meridian M u x)
    (H : FirstHurewicz) (w : M.H₁) :
    FaceGenerator M u w ↔ Signed (ofAdd w) (H.iso M (Group.Abelianization.of x)) := by
  constructor
  · exact fun a => a.signed h H
  · rintro (a|a)
    · have hw : w = (H.iso M (Group.Abelianization.of x)).toAdd := congrArg toAdd a
      rw [hw]
      exact h.face_generator H
    · have hinv : Meridian M u x⁻¹ := by
        obtain ⟨D,j,e,hD,hj,rfl⟩ := h
        exact ⟨D,j,(MulEquiv.inv Zed).trans e,hD,hj,by simp⟩
      have m := hinv.face_generator H
      rw [map_inv,map_inv,← a] at m
      exact m

namespace Appendix.Link

variable {m : ℕ} {L : Link 2 m} {D : LinkData (Fin m)}

def MeridianClass (L : Link 2 m) (i : Fin m) (v : Singular L.Complement) : Prop :=
  ∃ (x : L.Complement) (μ : FundamentalGroup L.Complement x),
    L.SmoothMeridian x i μ ∧ Classifying.LoopClass μ v

theorem smooth_iff_face (e : L.coordinates = D.L) (H : FirstHurewicz)
    (i : Fin m) {x : L.Complement} {μ : FundamentalGroup L.Complement x}
    (h : L.SmoothMeridian x i μ) (v : Singular L.Complement) :
    Classifying.LoopClass μ v ↔
      FaceGenerator D.O (D.u i) ((chartModel e).singIso.symm v) := by
  obtain ⟨a⟩ := LocalGenerator.paths ((L.modelOf D e).homeo x) D.O.base
  have b := (meridian_comparison e x a i μ).mp h
  exact ((chartModel e).return_iff H a μ v).trans (b.face_iff H _).symm

theorem smooth_exists (e : L.coordinates = D.L) (i : Fin m) (x : L.Complement) :
    ∃ μ, L.SmoothMeridian x i μ := by
  obtain ⟨b,hb⟩ := D.meridians_exist SphereTopology.sphere_two
  obtain ⟨j,hj,_⟩ := PeripheralEnds.open_inclusion D
  have h : Meridian D.O (D.u i) (j.π (b i)) :=
    ((hb i).map j).congr (by rw [hj,id_comp]; exact fun _ _ => rfl)
  obtain ⟨a⟩ := LocalGenerator.paths ((L.modelOf D e).homeo x) D.O.base
  let q := comparison e x a
  refine ⟨q.symm (j.π (b i)), (meridian_comparison e x a i _).mpr ?_⟩
  exact (q.apply_symm_apply _).symm ▸ h

theorem meridianClass_iff (e : L.coordinates = D.L) (H : FirstHurewicz)
    (i : Fin m) (v : Singular L.Complement) :
    L.MeridianClass i v ↔ FaceGenerator D.O (D.u i) ((chartModel e).singIso.symm v) := by
  constructor
  · rintro ⟨b,μ,h,k⟩
    exact (smooth_iff_face e H i h v).mp k
  · intro h
    let b := (chartModel e).identify D.O.base
    obtain ⟨μ,k⟩ := smooth_exists e i b
    exact ⟨b,μ,k,(smooth_iff_face e H i k v).mpr h⟩

end Appendix.Link
end Brunnian
