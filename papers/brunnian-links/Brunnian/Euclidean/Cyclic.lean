module

public import Brunnian.Euclidean.Singular
public import Brunnian.Homology.FromFree
public import Brunnian.AtlasSpectrum.Image

/-!
# The divisor table on the open subset of the Mathlib sphere

Both the invariant and the meridians in this display are in the
singular homology of the open complement itself. The invariant involves
no tubular or basis choices. The meridians use actual smooth normal
charts. The equality is a set equality including both directions.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.Link
open Set Function Classifying

variable {m k : ℕ} {L : Link 2 m} {K : Link 2 k}
    {D : LinkData (Fin m)} {U : LinkData (Fin k)} {p : Fin m → ℕ}

/-- The signed cyclic surgery invariant of the actual open complement. -/
def cyclic (L : Link 2 m) : Set (Set (Singular L.Complement) × ℕ) :=
  L.charts.cyclic

structure IntegralBasis (L : Link 2 m) : Prop where
  exists_family : ∃ v : Fin m → Singular L.Complement, ∀ i, L.MeridianClass i (v i)
  basis : ∀ v : Fin m → Singular L.Complement, (∀ i, L.MeridianClass i (v i)) →
    ∃ e : (Fin m →₀ ℤ) ≃+ Singular L.Complement, ∀ i, e (Finsupp.single i 1) = v i

structure DivisorTable (L : Link 2 m) (p : Fin m → ℕ) : Prop extends L.IntegralBasis where
  formula : ∀ v : Fin m → Singular L.Complement, (∀ i, L.MeridianClass i (v i)) →
    L.cyclic = {z | 2 ≤ z.2 ∧ ∃ i, z.1 = {v i,-v i} ∧ z.2 ∣ p i}

theorem integral_basis_of_faces (e : L.coordinates = D.L) (H : FirstHurewicz)
    (b : IntegralMeridians D.O D.u) : L.IntegralBasis := by
  let q : D.O.H₁ ≃+ Singular L.Complement := (chartModel e).singIso
  obtain ⟨w,h⟩ := b.generators
  constructor
  · refine ⟨q ∘ w,fun i => (meridianClass_iff e H i _).mpr ?_⟩
    change FaceGenerator D.O (D.u i) (q.symm (q (w i)))
    rw [q.symm_apply_apply]
    exact h i
  · intro v hv
    obtain ⟨a,ha⟩ := b.basis (q.symm ∘ v)
      (fun i => (meridianClass_iff e H i _).mp (hv i))
    exact ⟨a.trans q,fun i => (congrArg q (ha i)).trans (q.apply_symm_apply _)⟩

theorem table (e : L.coordinates = D.L) (W : Whitney) (H : FirstHurewicz)
    (h : MeridianFormula D.O D.u p) : L.DivisorTable p := by
  refine ⟨integral_basis_of_faces e H (h.integral_basis H),?_⟩
  intro v hv
  let q := (chartModel e).singIso
  let w := q.symm ∘ v
  have h1 : ∀ i, FaceGenerator D.O (D.u i) (w i) :=
    fun i => (meridianClass_iff e H i _).mp (hv i)
  have h2 := ((chartModel e).divisors_iff W H w p).mpr ((Integral.formula H h).calculate w h1)
  have he : (chartModel e).singIso ∘ w = v := funext fun _ => q.apply_symm_apply _
  rw [he] at h2
  exact h2

open scoped Manifold ContDiff

theorem cyclic_invariant (e : L.coordinates = D.L) (u : K.coordinates = U.L)
    (W : Whitney) (H : FirstHurewicz) (f : L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain) :
    singularPush (⟨f,f.continuous⟩ : C(L.Complement,K.Complement)) L.cyclic = K.cyclic :=
  (chartModel e).singular_invariant (chartModel u) W H _
    ((charts_diff_iff e u f).mpr ⟨f,fun _ => rfl⟩)

end Brunnian.Appendix.Link
