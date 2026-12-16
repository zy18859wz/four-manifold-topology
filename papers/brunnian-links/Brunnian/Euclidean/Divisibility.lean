module

public import Brunnian.Euclidean.Subset

/-!
# Unmarked embeddings and visible signed meridians

An isomorphism on fundamental groups forces equal ranks. Every target
meridian appearing in the table comes from a different source meridian
whose exponent is a multiple. There is no assertion on invisible axes.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Classifying Appendix Manifold Library Integral
open scoped Manifold ContDiff

variable {m n : ℕ} {L : Link 2 m} {B : Link 2 n}
    {p : Fin m → ℕ} {q : Fin n → ℕ}
    {v : Fin m → Singular L.Complement} {w : Fin n → Singular B.Complement}

namespace Appendix.Link.DivisorTable

variable (h : L.DivisorTable p) (j : B.DivisorTable q)
    (hv : ∀ i, L.MeridianClass i (v i)) (hw : ∀ i, B.MeridianClass i (w i))

include h hv in
theorem distinct : Injective (fun i => signed (v i)) := by
  obtain ⟨e,he,_⟩ := h.parameters hv
  intro i k eq
  apply signed_axisClass_iff.mp
  apply (Signed.map_iff e).mp
  rw [he,he]
  exact signed_eq_iff.mp eq

include h j hv hw in
theorem restriction (hq : ∀ i, 0 < q i)
    (F : C(L.Complement,B.Complement)) (bj : Bijective (singularMap F))
    (sub : B.cyclic ⊆ singularPush F L.cyclic) :
    ∃ σ : Fin n ≃ Fin m, (∀ i, q i ∣ p (σ i)) ∧
      ∀ i, 2 ≤ q i → signed (singularMap F (v (σ i))) = signed (w i) := by
  classical
  obtain ⟨a,_,_⟩ := h.parameters hv
  obtain ⟨b,_,_⟩ := j.parameters hw
  let e := (a.trans (AddEquiv.toMultiplicative (AddEquiv.ofBijective (singularMap F) bj))).trans
    b.symm
  have eq : m = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive e))
  subst n
  have vis (i : {i // 2 ≤ q i}) : ∃ k, q i.val ∣ p k ∧
      signed (singularMap F (v k)) = signed (w i.val) := by
    have mem := (j.at_meridian hw i.val (q i.val)).mpr ⟨i.property,dvd_refl _⟩
    obtain ⟨⟨s,d⟩,hc,hu⟩ := sub mem
    change (singularMap F '' s,d) = (signed (w i.val),q i.val) at hu
    obtain ⟨hs,hdeg⟩ := Prod.mk.inj hu
    subst d
    rw [h.formula v hv] at hc
    obtain ⟨_,k,rfl,hd⟩ := hc
    exact ⟨k,hd,(by simpa [signed] using hs)⟩
  choose f hd a using vis
  have inj : Injective f := by
    intro i k eq
    apply Subtype.ext
    apply j.distinct hw
    exact (a i).symm.trans ((congrArg (fun r => signed (singularMap F (v r))) eq).trans (a k))
  let t := Equiv.ofInjective f inj
  refine ⟨t.extendSubtype,fun i => ?_,fun i hi => ?_⟩
  · by_cases hi : 2 ≤ q i
    · rw [Equiv.extendSubtype_apply_of_mem t i hi]
      exact hd ⟨i,hi⟩
    · have := hq i
      rw [show q i = 1 by omega]
      exact one_dvd _
  · rw [Equiv.extendSubtype_apply_of_mem t i hi]
    exact a ⟨i,hi⟩

end Appendix.Link.DivisorTable

namespace Paper

theorem open_permutation (t : Surfaces) (r : SmoothReplacement)
    (a : Restriction) (H : FirstHurewicz)
    (h : L.DivisorTable p) (j : B.DivisorTable q)
    (hv : ∀ i, L.MeridianClass i (v i)) (hw : ∀ i, B.MeridianClass i (w i))
    (hq : ∀ i, 0 < q i)
    {f : L.domain → B.domain} (hf : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ f)
    (x : L.Complement)
    (hi : Bijective (FundamentalGroup.map (⟨f,hf.contMDiff.continuous⟩ :
      C(L.Complement,B.Complement)) x)) :
    let F : C(L.Complement,B.Complement) := ⟨f,hf.contMDiff.continuous⟩
    ∃ σ : Fin n ≃ Fin m, (∀ i, q i ∣ p (σ i)) ∧
      ∀ i, 2 ≤ q i → signed (singularMap F (v (σ i))) = signed (w i) := by
  obtain ⟨bj,sub⟩ := lemma_4_3_mathlib t r a H hf x hi
  exact h.restriction j hv hw hq _ bj sub

end Paper
end Brunnian
