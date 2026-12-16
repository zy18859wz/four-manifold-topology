module

public import Brunnian.Background.Transverse
public import Brunnian.Partner.SphereBodies

/-!
# Isotopies of disjoint curves

The endpoints are parametrized and the support is a compact subset of
the intrinsic interior. No orientability or normal trivialization is used.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace Curve

/-- Smooth isotopy extension, for finite disjoint unions of compact
manifolds in the interior. The two ends of the interval are included. -/
def IsotopyExtension : Prop :=
  ∀ {m n : ℕ} {A : Body m} {X : Body n}, A.Compact →
    ∀ {ι : Type} [Finite ι] {F : ι → ℝ × V → V},
    (∀ i, SmoothOn (F i) (TrackSpace A.pts)) →
    (∀ t ∈ Times, System A.pts (inside n X.pts) (atTime F t)) →
    ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C),
        ∀ t ∈ Times, ∀ i, ∀ x ∈ A.pts, H.F (t,atTime F 0 i x) = (t,atTime F t i x)

/-- Relative general position turns free homotopies into a simultaneous
ambient isotopy in any target of dimension at least four. -/
theorem isotopy (P : RelativeTransversality) (E : IsotopyExtension)
    {n : ℕ} (hn : 4 ≤ n) {A : Body 1} {X : Body n} (ha : A.Closed)
    {ι : Type} [Finite ι] {f g : ι → V → V}
    (hf : System A.pts (inside n X.pts) f) (hg : System A.pts (inside n X.pts) g)
    (h : ∀ i, FreelyHomotopic A.pts X.pts (f i) (g i)) :
    ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C), ∀ i, EqOn (H.last ∘ f i) (g i) A.pts := by
  obtain ⟨F,r,_,ends⟩ := P A X ha h
  obtain ⟨e₀,e₁⟩ := ends hf hg
  have a (t : ℝ) (ht : t ∈ Times) : System A.pts (inside n X.pts) (atTime F t) := by
    rcases ht.1.eq_or_lt with e|u
    · subst t
      exact hf.congr e₀
    rcases ht.2.eq_or_lt with e|v
    · subst t
      exact hg.congr e₁
    exact r.embeddings hn ha.1 ⟨u,v⟩
  obtain ⟨C,hc,s,H,b⟩ := E (X := X) ha.1 r.smooth a
  refine ⟨C,hc,s,H,fun i x hx => ?_⟩
  have e := b 1 (right_mem_Icc.mpr zero_le_one) i x hx
  rw [e₀ i hx,e₁ i hx] at e
  exact congrArg Prod.snd e

end Curve

theorem circle_isotopy (P : Curve.RelativeTransversality) (E : Curve.IsotopyExtension)
    {X : Four} {ι : Type} [Finite ι] {f g : ι → V → V}
    (hf : Curve.System (sphere 1) (int4 X.pts) f)
    (hg : Curve.System (sphere 1) (int4 X.pts) g)
    (h : ∀ i, FreelyHomotopic (sphere 1) X.pts (f i) (g i)) :
    ∃ C : Region, IsCompact C ∧ C ⊆ int4 X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C), ∀ i, EqOn (H.last ∘ f i) (g i) (sphere 1) := by
  obtain ⟨A,hA,ha⟩ := sphere_body (n := 1) (by decide) (by decide)
  rw [← hA] at hf hg h ⊢
  exact Curve.isotopy P E (X := X) le_rfl ha hf hg h

end Brunnian
