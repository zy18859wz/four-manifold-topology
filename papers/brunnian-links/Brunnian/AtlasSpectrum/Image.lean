module

public import Brunnian.AtlasSpectrum.Cyclic
public import Brunnian.AtlasSpectrum.Restriction

/-!
# Lemma 4.3 in singular homology

The map on H₁ is induced by the original embedding. Its bijectivity is
deduced from that of the fundamental group map. No comparison or choice
of basepoint appears in either signed set.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Classifying Integral

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {x : E} {d : ℕ}

namespace Classifying

def singularPush (f : C(E,F)) (D : Set (Set (Singular E) × ℕ)) :
    Set (Set (Singular F) × ℕ) :=
  (fun z => (singularMap f '' z.1,z.2)) '' D

namespace Realization
variable (P : Realization A) (Q : Realization B) (W : Whitney) (H : FirstHurewicz)

include W in
theorem cyclic_push (f : C(E,F)) (i : Emb P.body Q.body)
    (h : ∀ z, i.f (P.point z) = Q.point (f z)) :
    singularPush f A.cyclic =
      (fun z => (Q.singIso '' z.1,z.2)) '' Integral.push i (Integral.cyclic H P.body) := by
  rw [P.singularCyclic_eq W H,singularPush,Integral.push,image_image,image_image]
  apply congrArg (fun u => u '' Integral.cyclic H P.body)
  funext z
  refine Prod.ext ?_ rfl
  change singularMap f '' (P.singIso '' z.1) = Q.singIso '' (i.integral '' z.1)
  rw [image_image,image_image]
  exact congrArg (fun u => u '' z.1) (funext (P.singIso_embedding Q f i h)).symm

include P Q H in
theorem singular_bijective (f : C(E,F)) (hf : A.Embedding B f univ univ)
    (h : Bijective (FundamentalGroup.map f x)) : Bijective (singularMap f) := by
  obtain ⟨i,hi,k⟩ := P.realize Q f hf
  have bj := i.integral_bijective H ((k x).properties.2.1.mp h)
  have he : ⇑(singularMap f) = Q.singIso ∘ i.integral ∘ P.singIso.symm := by
    funext v
    obtain ⟨w,rfl⟩ := P.singIso.surjective v
    rw [comp_apply,comp_apply,AddEquiv.symm_apply_apply,P.singIso_embedding Q f i hi]
  rw [he]
  exact Q.singIso.bijective.comp (bj.comp P.singIso.symm.bijective)

include P Q H in
theorem singular_restrict (p : Library.Restriction) (f : C(E,F))
    (hf : A.Embedding B f univ univ) (h : Bijective (FundamentalGroup.map f x))
    (ho : A.Orientable) : B.cyclic ⊆ singularPush f A.cyclic := by
  obtain ⟨i,hi,k⟩ := P.realize Q f hf
  rw [P.cyclic_push Q p.whitney H f i hi,Q.singularCyclic_eq p.whitney H]
  exact image_mono (Paper.lemma_4_3 p H i ((k x).properties.2.1.mp h) (P.orientable_iff.mp ho))

include P Q W H in
theorem singular_invariant (f : C(E,F)) (hf : A.Diffeomorphism B f univ univ) :
    singularPush f A.cyclic = B.cyclic := by
  obtain ⟨i,hi,_⟩ := P.realize Q f hf.toEmbedding
  have hd := (P.diff_iff Q (a := i.f) (fun x _ => hi x)).mp hf
  rw [P.full,Q.full] at hd
  rw [P.cyclic_push Q W H f i hi,Q.singularCyclic_eq W H,Integral.image H i hd]

end Realization
end Classifying

namespace Paper
variable [ConnectedSpace E] [T2Space E] [SecondCountableTopology E]
    [ConnectedSpace F] [T2Space F] [SecondCountableTopology F]

theorem definition_4_2_atlas (W : Whitney) (H : FirstHurewicz)
    (x : E) (v : Singular E) (d : ℕ) :
    (signed v,d) ∈ A.cyclic ↔ ∃ y, LoopClass y v ∧ A.Test x y d := by
  obtain ⟨P⟩ := A.realization W
  rw [P.cyclic_at W H,P.loopTest_iff H]

theorem primitive_atlas (W : Whitney) (H : FirstHurewicz) {v : Singular E}
    (h : (signed v,d) ∈ A.cyclic) : Primitive v := by
  obtain ⟨P⟩ := A.realization W
  exact P.cyclic_primitive W H h

theorem invariant_atlas (W : Whitney) (H : FirstHurewicz)
    (f : C(E,F)) (hf : A.Diffeomorphism B f univ univ) :
    singularPush f A.cyclic = B.cyclic := by
  obtain ⟨P⟩ := A.realization W
  obtain ⟨Q⟩ := B.realization W
  exact P.singular_invariant Q W H f hf

theorem lemma_4_3_atlas (p : Library.Restriction) (H : FirstHurewicz)
    (f : C(E,F)) (hf : A.Embedding B f univ univ) (x : E)
    (h : Bijective (FundamentalGroup.map f x)) (ho : A.Orientable) :
    Bijective (singularMap f) ∧ B.cyclic ⊆ singularPush f A.cyclic := by
  obtain ⟨P⟩ := A.realization p.whitney
  obtain ⟨Q⟩ := B.realization p.whitney
  exact ⟨P.singular_bijective Q H f hf h,P.singular_restrict Q H p f hf h ho⟩

theorem lemma_4_3_atlas_class (p : Library.Restriction) (H : FirstHurewicz)
    (f : C(E,F)) (hf : A.Embedding B f univ univ) (x : E)
    (h : Bijective (FundamentalGroup.map f x)) (ho : A.Orientable)
    (v : Singular E) (d : ℕ) :
    (signed (singularMap f v),d) ∈ B.cyclic → (signed v,d) ∈ A.cyclic := by
  obtain ⟨bj,sub⟩ := lemma_4_3_atlas p H f hf x h ho
  intro hv
  obtain ⟨⟨s,k⟩,hs,e⟩ := sub hv
  change (singularMap f '' s,k) = (signed (singularMap f v),d) at e
  obtain ⟨he,rfl⟩ := Prod.mk.inj e
  have eq : s = signed v := Set.image_injective.mpr bj.injective (he.trans (by simp [signed]))
  rwa [← eq]

end Paper
end Brunnian
