module

public import Brunnian.AtlasSpectrum.Cyclic

/-!
# Meridian classes in arbitrary charts

A meridian is the image of either generator of the singular first
homology of a product face. Only the parametrization on the face
enters this definition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Integral

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} {m : ℕ}

namespace Atlas

def FaceGenerator (A : Atlas 4 E) (u : V → E) (v : Singular E) : Prop :=
  ∃ (C : Body 3) (f : C(C.pts,E)) (e : ℤ ≃+ C.H₁), C.pts = seam ∧
    (native C).Embedding A f univ univ ∧ (∀ z : C.pts, f z = u z.val) ∧
    singularMap f (e 1) = v

def divisors {G : Type} [AddGroup G] (v : Fin m → G) (p : Fin m → ℕ) :
    Set (Set G × ℕ) :=
  {z | 2 ≤ z.2 ∧ ∃ i, z.1 = signed (v i) ∧ z.2 ∣ p i}

/-- Existence of face generators and the full table for any choice of them. -/
structure Formula (A : Atlas 4 E) (a : Fin m → V → E) (p : Fin m → ℕ) : Prop where
  generators : ∃ v : Fin m → Singular E, ∀ i, A.FaceGenerator (a i) (v i)
  calculate : ∀ v : Fin m → Singular E, (∀ i, A.FaceGenerator (a i) (v i)) →
    A.cyclic = divisors v p

end Atlas

namespace Realization
variable (P : Realization A)

theorem singIso_along {n : ℕ} {M : Body n} (f : C(M.pts,E)) (i : Emb M P.body)
    (h : ∀ z : M.pts, i.f z.val = P.point (f z)) (v : M.H₁) :
    P.singIso (i.integral v) = singularMap f v := by
  let e : C(P.body.pts,E) := ⟨P.identify,P.identify.continuous⟩
  have eq : e.comp i.emb.map = f := by
    apply ContinuousMap.ext
    intro z
    apply P.inj
    change (P.identify.symm (P.identify (i.emb.map z))).val = _
    rw [Homeomorph.symm_apply_apply]
    exact h z
  exact (singularMap_comp e i.emb.map v).symm.trans
    (congrArg (fun k => singularMap k v) eq)

theorem face_iff {u : V → E} {a : V → V} (h : EqOn a (P.point ∘ u) seam)
    (v : P.body.H₁) :
    A.FaceGenerator u (P.singIso v) ↔ FaceGenerator P.body a v := by
  constructor
  · rintro ⟨C,f,e,hC,hf,hu,hv⟩
    have he (z : C.pts) : a z.val = P.point (f z) :=
      (h (hC.le z.property)).trans (congrArg P.point (hu z).symm)
    let i := Emb.ofMap C P.body (((native C).full_embedding_iff P f he).mp hf)
    exact ⟨C,i,e,hC,fun _ _ => rfl,P.singIso.injective
      ((P.singIso_along f i he _).trans hv)⟩
  · rintro ⟨C,i,e,hC,hi,rfl⟩
    obtain ⟨f,hf,he,_⟩ := (native C).recover P i
    have he' (z : C.pts) : i.f z.val = P.point (f z) := he z
    exact ⟨C,f,e,hC,hf,fun z => P.inj ((he' z).symm.trans
      ((hi (hC.le z.property)).trans (h (hC.le z.property)))),
      (P.singIso_along f i he' _).symm⟩

theorem divisors_image (v : Fin m → P.body.H₁) (p : Fin m → ℕ) :
    (fun z => (P.singIso '' z.1,z.2)) '' Integral.divisors v p =
      Atlas.divisors (P.singIso ∘ v) p := by
  ext ⟨s,d⟩
  constructor
  · rintro ⟨⟨t,k⟩,⟨hk,i,rfl,hi⟩,e⟩
    rw [← e]
    exact ⟨hk,i,by simp [signed],hi⟩
  · rintro ⟨hd,i,rfl,hi⟩
    exact ⟨(signed (v i),d),⟨hd,i,rfl,hi⟩,by simp [signed]⟩

theorem divisors_iff (W : Whitney) (H : FirstHurewicz)
    (v : Fin m → P.body.H₁) (p : Fin m → ℕ) :
    A.cyclic = Atlas.divisors (P.singIso ∘ v) p ↔
      Integral.cyclic H P.body = Integral.divisors v p := by
  let u (z : Set P.body.H₁ × ℕ) := (P.singIso '' z.1,z.2)
  have hu : Injective u := by
    rintro ⟨s,d⟩ ⟨t,k⟩ h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Set.image_injective.mpr P.singIso.injective e) rfl
  rw [P.singularCyclic_eq W H,← P.divisors_image]
  exact (Set.image_injective.mpr hu).eq_iff

theorem formula_iff (W : Whitney) (H : FirstHurewicz)
    {u : Fin m → V → E} {a : Fin m → V → V}
    (h : ∀ i, EqOn (a i) (P.point ∘ u i) seam) (p : Fin m → ℕ) :
    A.Formula u p ↔ Integral.Formula H P.body a p := by
  constructor
  · rintro ⟨⟨v,hv⟩,calc'⟩
    refine ⟨⟨P.singIso.symm ∘ v,fun i => (P.face_iff (h i) _).mp ?_⟩,?_⟩
    · simpa only [comp_apply,AddEquiv.apply_symm_apply] using hv i
    · intro w hw
      exact (P.divisors_iff W H w p).mp
        (calc' _ (fun i => (P.face_iff (h i) _).mpr (hw i)))
  · rintro ⟨⟨v,hv⟩,calc'⟩
    refine ⟨⟨P.singIso ∘ v,fun i => (P.face_iff (h i) _).mpr (hv i)⟩,?_⟩
    intro w hw
    let t := P.singIso.symm ∘ w
    have he : P.singIso ∘ t = w := funext (fun i => P.singIso.apply_symm_apply (w i))
    rw [← he]
    refine (P.divisors_iff W H t p).mpr (calc' t (fun i => (P.face_iff (h i) _).mp ?_))
    simpa only [t,comp_apply,AddEquiv.apply_symm_apply] using hw i

end Realization
end Brunnian.Classifying
