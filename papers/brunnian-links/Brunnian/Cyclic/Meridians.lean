module

public import Brunnian.Cyclic.Exact
public import Brunnian.Links.Models
public import Mathlib.Algebra.Group.Int.Units

/-!
# Independence of the meridian coordinates

The divisor table makes sense without choosing paths or orientations.
Only individual meridians are required for the display, even if the
chosen basings fail to give a simultaneous free basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem cyclic_sign {G : Type} [Group G] (e f : Zed ≃* G) :
    Signed (e zGen) (f zGen) := by
  obtain ⟨m,hm⟩ := cyclic_generated f (e zGen)
  obtain ⟨n,hn⟩ := cyclic_generated e (f zGen)
  have h : m * n = 1 := by
    apply IsMulTorsionFree.zpow_right_injective zGen_ne
    apply f.injective
    change f (zGen ^ (m*n)) = f (zGen ^ (1 : ℤ))
    rw [map_zpow,zpow_mul,hm,hn,zpow_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with rfl | rfl
  · exact Or.inl (by simpa only [zpow_one] using hm.symm)
  · exact Or.inr (by simpa only [zpow_neg_one] using hm.symm)

variable {M : Four} {u : V → V} {x y : M.π}

/-- All choices of paths and generators for a fixed product tube give the
same signed homology class. -/
theorem Meridian.homology_signed (h : Meridian M u x) (k : Meridian M u y) :
    Signed (Group.Abelianization.of x) (Group.Abelianization.of y) := by
  obtain ⟨A,a,e,hA,ha,rfl⟩ := h
  obtain ⟨B,b,f,hB,hb,rfl⟩ := k
  let t := Emb.incl A B (hA.trans hB.symm).le
  have bt : Bijective t.π := t.bijective (by
    change IsDiff id A.pts B.pts
    rw [hA,hB]
    exact .id _)
  have eq : EqOn (b.comp t).f a.f A.pts :=
    fun _ hz => (hb (hA.le hz)).trans (ha (hA.le hz)).symm
  obtain ⟨w,hw⟩ := ((b.comp t).induced.congr eq).conjugate a.induced
  rw [hw,map_mul,map_mul,map_inv,mul_comm (Group.Abelianization.of w),mul_inv_cancel_right]
  exact ((cyclic_sign (e.trans (t.equiv bt)) f).map b.π).map Group.Abelianization.of

variable {m : ℕ} {p : Fin m → ℕ} {a : Fin m → V → V}
    {b : FreeGroup (Fin m) ≃* M.π}

/-- Geometric formulation of the displayed equality in Theorem 4.4. -/
def MeridianFormula (M : Four) (a : Fin m → V → V) (p : Fin m → ℕ) : Prop :=
  (∃ b, MeridianBasis M a b ∧ ExactSpectrum M b p) ∧
  ∀ μ : Fin m → M.π, (∀ i, Meridian M (a i) (μ i)) →
    cyclicSurgery M = divisorPairs (fun i => Group.Abelianization.of (μ i)) p

theorem ExactSpectrum.meridian_formula (h : ExactSpectrum M b p) (hb : MeridianBasis M a b) :
    MeridianFormula M a p := by
  refine ⟨⟨b,hb,h⟩,fun μ hμ => h.formula.trans ?_⟩
  have eq (i : Fin m) : signedClass (homologyBasis b i) =
      signedClass (Group.Abelianization.of (μ i)) :=
    signedClass_eq_iff.mpr ((hb i).homology_signed (hμ i))
  ext z
  simp only [divisorPairs,mem_ofPred_eq,eq]

theorem MeridianBasis.along {N : Four} {a' : Fin m → V → V} (h : MeridianBasis M a b)
    (j : Emb M N) (hj : Bijective j.π) (e : ∀ i, EqOn (j.f ∘ a i) (a' i) seam) :
    MeridianBasis N a' (b.trans (j.equiv hj)) :=
  fun i => ((h i).map j).congr (e i)

end Brunnian
