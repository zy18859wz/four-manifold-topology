module

public import Brunnian.AtlasSpectrum.Faces
public import Brunnian.AtlasSpectrum.Image
public import Brunnian.AtlasSpectrum.Subsets

/-!
# Reading meridians along a specified inclusion

The interior omits the product faces. Its meridians are identified by
the actual singular homology map of its inclusion into the exterior.
The same comparison applies to any embedding with the stated properties.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Integral

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {m : ℕ}

namespace Atlas

structure Along (A : Atlas 4 E) (B : Atlas 4 F) (f : C(E,F))
    (a : Fin m → V → F) (p : Fin m → ℕ) : Prop where
  group : ∀ x, Bijective (FundamentalGroup.map f x)
  homology : Bijective (singularMap f)
  generators : ∃ v : Fin m → Singular E, ∀ i, B.FaceGenerator (a i) (singularMap f (v i))
  calculate : ∀ v : Fin m → Singular E, (∀ i, B.FaceGenerator (a i) (singularMap f (v i))) →
    A.cyclic = divisors v p

structure InteriorFormula (A : Atlas 4 E) (a : Fin m → V → E) (p : Fin m → ℕ) : Prop where
  literal : ∃ D : Atlas 4 A.interior, D.Diffeomorphism A Subtype.val univ A.interior
  along : ∀ {G : Type} [TopologicalSpace G] (D : Atlas 4 G) (f : C(G,E)),
    D.Diffeomorphism A f univ A.interior → D.Along A f a p

theorem InteriorFormula.subtype {a : Fin m → V → E} {p : Fin m → ℕ}
    (h : A.InteriorFormula a p) :
    ∃ D : Atlas 4 A.interior,
      D.Diffeomorphism A Subtype.val univ A.interior ∧
      D.Along A ⟨Subtype.val,continuous_subtype_val⟩ a p := by
  obtain ⟨D,hD⟩ := h.literal
  exact ⟨D,hD,h.along D _ hD⟩

end Atlas

namespace Realization

variable (P : Realization A) (Q : Realization B) (W : Whitney) (H : FirstHurewicz)
    {u : Fin m → V → F} {a : Fin m → V → V} {p : Fin m → ℕ}

include W in
theorem along_iff (f : C(E,F)) (j : Emb P.body Q.body)
    (h : ∀ x, j.f (P.point x) = Q.point (f x))
    (ha : ∀ i, EqOn (a i) (Q.point ∘ u i) seam) :
    A.Along B f u p ↔ Bijective j.π ∧
      (∃ v : Fin m → P.body.H₁, ∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) ∧
      ∀ v : Fin m → P.body.H₁, (∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) →
        Integral.cyclic H P.body = Integral.divisors v p := by
  have test (i : Fin m) (w : P.body.H₁) :
      B.FaceGenerator (u i) (singularMap f (P.singIso w)) ↔
        FaceGenerator Q.body (a i) (j.integral w) := by
    rw [← P.singIso_embedding Q f j h,Q.face_iff (ha i)]
  obtain ⟨x⟩ := P.nonempty
  constructor
  · rintro ⟨bj,_,⟨v,hv⟩,calc'⟩
    refine ⟨(P.match_loops Q f j h x).properties.2.1.mp (bj x),
      ⟨P.singIso.symm ∘ v,fun i => (test i _).mp ?_⟩,?_⟩
    · simpa only [comp_apply,AddEquiv.apply_symm_apply] using hv i
    · intro w hw
      exact (P.divisors_iff W H w p).mp
        (calc' _ (fun i => (test i _).mpr (hw i)))
  · rintro ⟨bj,⟨v,hv⟩,calc'⟩
    have hf := (P.full_embedding_iff Q f h).mpr j.emb
    have grp (y : E) := (P.match_loops Q f j h y).properties.2.1.mpr bj
    refine ⟨grp,P.singular_bijective Q H f hf (grp x),
      ⟨P.singIso ∘ v,fun i => (test i _).mpr (hv i)⟩,?_⟩
    intro w hw
    let t := P.singIso.symm ∘ w
    have he : P.singIso ∘ t = w := funext (fun i => P.singIso.apply_symm_apply (w i))
    rw [← he]
    refine (P.divisors_iff W H t p).mpr (calc' t (fun i => (test i _).mp ?_))
    simpa only [t,comp_apply,AddEquiv.apply_symm_apply] using hw i

include W in
theorem interior_formula (C : InteriorCollar) (ha : ∀ i, EqOn (a i) (Q.point ∘ u i) seam)
    (h : ∀ {I : Four}, I.pts = int4 Q.body.pts →
      ∃ j : Emb I Q.body, j.f = id ∧ Bijective j.π ∧
        (∃ v : Fin m → I.H₁, ∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) ∧
        ∀ v : Fin m → I.H₁, (∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) →
          Integral.cyclic H I = Integral.divisors v p) :
    B.InteriorFormula u p := by
  refine ⟨Q.interior_atlas C,?_⟩
  intro G t D f hf
  obtain ⟨I,_,_,he,_⟩ := C Q.body
  obtain ⟨R,hr,eq⟩ := Q.on_subset hf I (he.trans Q.interior.symm)
  obtain ⟨j,hj,k⟩ := h (I := R.body) (hr.trans he)
  exact (R.along_iff Q W H f j (fun z =>
    (congrFun hj (R.point z)).trans (eq z)) ha).mpr k

include W in
theorem interior_formula_iff (C : InteriorCollar)
    (ha : ∀ i, EqOn (a i) (Q.point ∘ u i) seam) :
    B.InteriorFormula u p ↔
      ∀ {I : Four}, I.pts = int4 Q.body.pts →
      ∃ j : Emb I Q.body, j.f = id ∧ Bijective j.π ∧
        (∃ v : Fin m → I.H₁, ∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) ∧
        ∀ v : Fin m → I.H₁, (∀ i, FaceGenerator Q.body (a i) (j.integral (v i))) →
          Integral.cyclic H I = Integral.divisors v p := by
  refine ⟨?_,Q.interior_formula W H C ha⟩
  intro h I he
  have hd := Q.decode_diff I (he.trans Q.interior.symm)
  let f : C(I.pts,F) := ⟨Q.decode ∘ Subtype.val,continuousOn_univ.mp hd.smooth.1⟩
  let j := Emb.incl I Q.body (he.le.trans inside_subset)
  have hj (z : I.pts) : j.f ((native I).point z) = Q.point (f z) :=
    (Q.point_decode (inside_subset (he.le z.property))).symm
  exact ⟨j,rfl,((native I).along_iff Q W H f j hj ha).mp (h.along _ f hd)⟩

end Realization
end Brunnian.Classifying
