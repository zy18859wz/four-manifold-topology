module

public import Brunnian.Appendix.SmoothCriterion
public import Brunnian.Algebra.Residual

/-!
# A rank bound upgrades a meridional epimorphism to a basis

The two surjections between the link group and the free group
compose to a surjective endomorphism of a finite-rank free group.
Hopficity then identifies the original meridional epimorphism itself
as an isomorphism. A simultaneous change of basepoint preserves the
geometric meaning of every generator.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function Appendix CategoryTheory FundamentalGroupoid

theorem bijective_of_rank_bound {ι G : Type} [Finite ι] [Group G]
    {q : FreeGroup ι →* G} (hq : Surjective q) {χ : G →* FreeGroup ι} (hχ : Surjective χ) :
    Bijective χ := by
  have e := free_hopfian (χ.comp q) (hχ.comp hq)
  refine ⟨?_,hχ⟩
  intro x y h
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  exact congrArg q (e h)

variable {n m : ℕ} {L U : Link n m} {b c : L.Complement} {i : Fin m}
    {μ : FundamentalGroup L.Complement b}

theorem meridian_rebase (k : mk b ≅ mk c) (h : L.IsMeridian b i μ) :
    L.IsMeridian c i (k.conj μ) := by
  obtain ⟨a,ha,hs,hc,x,β,γ,turn,rfl⟩ := h
  obtain ⟨δ,hd⟩ := basing_onto (basing β ≪≫ k)
  refine ⟨a,ha,hs,hc,x,δ,γ,turn,?_⟩
  rw [← based,← based,hd,Iso.trans_conj]

theorem smooth_rebase (k : mk b ≅ mk c) (h : L.SmoothMeridian b i μ) :
    L.SmoothMeridian c i (k.conj μ) := by
  obtain ⟨A,a,u,β,e⟩ := h
  obtain ⟨δ,hd⟩ := basing_onto (basing β ≪≫ k)
  refine ⟨A,a,u,δ,?_⟩
  rw [← based,hd,Iso.trans_conj,based]
  exact e.map _

/-- The inverse of the actual epimorphism has based smooth meridians
as its basis vectors at the original basepoint. -/
theorem basis_of_surjections {q : FreeGroup (Fin m) →* FundamentalGroup L.Complement b}
    (hq : Surjective q) {χ : FundamentalGroup L.Complement b →* FreeGroup (Fin m)}
    (hχ : Surjective χ)
    (h : ∀ i, ∃ μ, L.SmoothMeridian b i μ ∧ χ μ = FreeGroup.of i) :
    ∃ e : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement b,
      (∀ i, L.SmoothMeridian b i (e (FreeGroup.of i))) ∧ ∀ g, χ (e g) = g := by
  let e := MulEquiv.ofBijective χ (bijective_of_rank_bound hq hχ)
  refine ⟨e.symm,fun i => ?_,e.apply_symm_apply⟩
  obtain ⟨μ,hμ,hg⟩ := h i
  have he : e.symm (FreeGroup.of i) = μ := e.symm_apply_eq.mpr hg.symm
  rw [he]
  exact hμ

theorem basis_of_epi (epi : L.HasSmoothMeridionalEpi)
    (rank : ∀ x : L.Complement,
      ∃ q : FreeGroup (Fin m) →* FundamentalGroup L.Complement x, Surjective q)
    (paths : ∀ x y : L.Complement, Joined x y) (b : L.Complement) :
    ∃ e : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement b,
      ∀ i, L.SmoothMeridian b i (e (FreeGroup.of i)) := by
  obtain ⟨x,χ,hχ,h⟩ := epi
  obtain ⟨q,hq⟩ := rank x
  obtain ⟨e,he,_⟩ := basis_of_surjections hq hχ h
  let k := basing (paths b x).somePath
  exact ⟨e.trans k.conj,fun i => smooth_rebase k (he i)⟩

theorem unlink_epi (sg : SmoothSmytheGutierrez) (hn : 1 ≤ n) (hm : 0 < m)
    (hU : U.IsUnlink) (h : S (n+2) ≃ₜ S (n+2)) (hh : h '' U.support = L.support) :
    L.HasSmoothMeridionalEpi := by
  have e := (sg hn hm U).mp hU.boundary
  exact (L.smoothEpi_iff hn).mpr (Link.HasMeridionalEpi.transport h hh hn
    ((U.smoothEpi_iff hn).mp e))

end Brunnian.Bouquet
