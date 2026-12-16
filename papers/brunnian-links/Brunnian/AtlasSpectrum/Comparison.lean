module

public import Brunnian.AtlasSpectrum.Recovery

/-!
# Divisibility for embeddings and equality for diffeomorphisms

A homology isomorphism giving the one-sided inclusion of tables matches
visible target classes to source classes with divisible exponents. A
permutation with this property also suffices for an abstract inclusion
of tables. The geometric application uses the actual homology map.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function Integral Multiplicative

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {m n : ℕ}
    {μ : Fin m → Singular E → Prop} {ν : Fin n → Singular F → Prop}
    {p : Fin m → ℕ} {q : Fin n → ℕ}

/-- An abstract comparison, in the direction of Lemma 4.3. -/
def Restricts (A : Atlas 4 E) (B : Atlas 4 F) : Prop :=
  ∃ g : Singular E ≃+ Singular F, ∀ v d,
    (signed (g v),d) ∈ B.cyclic → (signed v,d) ∈ A.cyclic

namespace Table
variable (h : A.Table μ p) (k : B.Table ν q)
include h k

theorem divide_signed (hq : ∀ i, 0 < q i) (g : Singular E ≃+ Singular F)
    (hg : ∀ v d, (signed (g v),d) ∈ B.cyclic → (signed v,d) ∈ A.cyclic) :
    ∃ σ : Fin n ≃ Fin m, (∀ i, q i ∣ p (σ i)) ∧
      ∀ i, 2 ≤ q i → ∀ v w, μ (σ i) v → ν i w → signed (g v) = signed w := by
  obtain rfl := h.rank k g
  obtain ⟨a,_,sa,ha⟩ := h
  obtain ⟨b,_,sb,hb⟩ := k
  let t := AddEquiv.toMultiplicative g
  let e := (b.trans t.symm).trans a.symm
  have comm (v : FreeH m) : t (a (e v)) = b v :=
    (congrArg t (a.apply_symm_apply _)).trans (t.apply_symm_apply _)
  have inc (x : FreeH m) (d : ℕ) (hx : axisSpectrum q x d) :
      axisSpectrum p (e x) d := by
    rw [← ha]
    apply hg
    change (signed (t (a (e x))).toAdd,d) ∈ B.cyclic
    rwa [comm,hb]
  choose f sf df using fun i : {i // 2 ≤ q i} =>
    (inc (axisClass i.val) (q i.val) ⟨i.property,i.val,Signed.refl _,dvd_refl _⟩).2
  have inj : Injective f := by
    intro i j he
    have s := sf i
    rw [he] at s
    exact Subtype.ext (signed_axisClass_iff.mp ((Signed.map_iff e).mp (s.trans (sf j).symm)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective inj
  refine ⟨σ,fun i => ?_,fun i hi v w hv hw => ?_⟩
  · by_cases hi : 2 ≤ q i
    · rw [show σ i = f ⟨i,hi⟩ from hσ ⟨i,hi⟩]
      exact df _
    · have := hq i
      rw [show q i = 1 by omega]
      exact one_dvd _
  · have hs := ((sf ⟨i,hi⟩).symm.map a).map t
    rw [comm,← hσ] at hs
    exact signed_eq_iff.mpr (((sa _ v hv).map t).trans (hs.trans (sb _ w hw).symm))

theorem restricts_iff (hq : ∀ i, 0 < q i) :
    A.Restricts B ↔ ∃ σ : Fin n ≃ Fin m, ∀ i, q i ∣ p (σ i) := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨σ,hσ,_⟩ := h.divide_signed k hq g hg
    exact ⟨σ,hσ⟩
  · rintro ⟨σ,hσ⟩
    obtain ⟨a,_,_,ha⟩ := h
    obtain ⟨b,_,_,hb⟩ := k
    let e := (FreeGroup.freeGroupCongr σ).abelianizationCongr
    let t := (a.symm.trans e.symm).trans b
    refine ⟨MulEquiv.toAdditive t,fun v d hv => ?_⟩
    obtain ⟨x,hx⟩ := a.surjective (ofAdd v)
    have eq : v = (a x).toAdd := congrArg toAdd hx.symm
    rw [eq,ha]
    rw [eq] at hv
    change (signed (t (a x)).toAdd,d) ∈ B.cyclic at hv
    rw [show t (a x) = b (e.symm x) from congrArg (fun z => b (e.symm z))
      (a.symm_apply_apply x),hb] at hv
    obtain ⟨hd,i,hs,div⟩ := hv
    have s := hs.map e
    rw [e.apply_symm_apply] at s
    exact ⟨hd,σ i,s,div.trans (hσ i)⟩

section Manifolds
variable [ConnectedSpace E] [T2Space E] [SecondCountableTopology E]
    [ConnectedSpace F] [T2Space F] [SecondCountableTopology F]

theorem embedding (P : Library.Restriction) (H : FirstHurewicz)
    (hq : ∀ i, 0 < q i) (f : C(E,F)) (hf : A.Embedding B f univ univ)
    (x : E) (bj : Bijective (FundamentalGroup.map f x)) (ho : A.Orientable) :
    ∃ σ : Fin n ≃ Fin m, (∀ i, q i ∣ p (σ i)) ∧
      ∀ i, 2 ≤ q i → ∀ v w, μ (σ i) v → ν i w → signed (singularMap f v) = signed w := by
  let g := AddEquiv.ofBijective (singularMap f) (Paper.lemma_4_3_atlas P H f hf x bj ho).1
  exact h.divide_signed k hq g (Paper.lemma_4_3_atlas_class P H f hf x bj ho)

theorem diffeomorphism (W : Whitney) (H : FirstHurewicz)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (f : C(E,F)) (hf : A.Diffeomorphism B f univ univ) :
    ∃ σ : Fin m ≃ Fin n, (∀ i, q (σ i) = p i) ∧
      ∀ i, 2 ≤ p i → ∀ v w, μ i v → ν (σ i) w → signed (singularMap f v) = signed w := by
  let g := singularEquiv hf.homeo
  refine h.recover_signed k hp hq g (fun v d => ?_)
  rw [← Paper.invariant_atlas W H f hf]
  have he : signed (g v) = singularMap f '' signed v := by
    change signed (singularMap f v) = _
    simp [signed]
  rw [he]
  let a (z : Set (Singular E) × ℕ) := (singularMap f '' z.1,z.2)
  have inj : Injective a := by
    rintro ⟨s,i⟩ ⟨t,j⟩ e
    obtain ⟨e',rfl⟩ := Prod.mk.inj e
    exact Prod.ext (Set.image_injective.mpr g.injective e') rfl
  exact (inj.mem_set_image (a := (signed v,d))).symm

end Manifolds
end Table
end Brunnian.Classifying.Atlas
