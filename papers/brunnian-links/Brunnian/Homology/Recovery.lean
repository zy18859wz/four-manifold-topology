module

public import Brunnian.Cyclic.Exact
public import Brunnian.Homology.Integral

/-!
# Recovering the tuple from singular homology

The two markings and choices of Hurewicz equivalence can be independent.
An isomorphism preserving the signed pairs forces equality of ranks
and the full multiset. The complement of the first projection in
the list of basis axes counts the entries equal to one.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Integral.Recovery
open Function Set Multiplicative

variable {M N : Four} {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    {b : FreeGroup (Fin m) ≃* M.π} {c : FreeGroup (Fin n) ≃* N.π}

def singularCoordinates (H : FirstHurewicz) (b : FreeGroup (Fin m) ≃* M.π) :
    FreeH m ≃* Multiplicative M.H₁ := b.abelianizationCongr.trans (H.iso M)

theorem in_coordinates (H : FirstHurewicz) (hx : ExactSpectrum M b p)
    (x : FreeH m) (d : ℕ) :
    (Integral.signed ((singularCoordinates H b x).toAdd),d) ∈ Integral.cyclic H M ↔
      axisSpectrum p x d := by
  rw [Integral.mem_cyclic]
  simp only [ofAdd_toAdd,singularCoordinates,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  exact hx x d

/-- Any abstract signed-pair preserving isomorphism of the two singular homology groups
recovers the tuple. The ranks need not be supplied as equal. -/
theorem recover_on_singular_groups (H G : FirstHurewicz) (hx : ExactSpectrum M b p)
    (hy : ExactSpectrum N c q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (e : M.H₁ ≃+ N.H₁)
    (he : ∀ v d, (Integral.signed v,d) ∈ Integral.cyclic H M ↔
      (Integral.signed (e v),d) ∈ Integral.cyclic G N) :
    m = n ∧ ∃ σ : Fin m ≃ Fin n, ∀ i, q (σ i) = p i := by
  let f := ((singularCoordinates H b).trans (AddEquiv.toMultiplicative e)).trans
    (singularCoordinates G c).symm
  have eq : m = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive f))
  subst n
  refine ⟨rfl,axisSpectrum_permutation hp hq f (fun v d => ?_)⟩
  rw [← in_coordinates H hx,← in_coordinates G hy,he]
  simp only [f,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  rfl

def projectedAxes (H : FirstHurewicz) (M : Four) : Set (Set M.H₁) :=
  Prod.fst '' Integral.cyclic H M

theorem count_ones (H : FirstHurewicz) (hx : ExactSpectrum M b p)
    (hp : ∀ i, 0 < p i) :
    Nat.card {i // p i = 1} = m - Nat.card (projectedAxes H M) := by
  let f (i : {i // 2 ≤ p i}) := Integral.signed (singularCoordinates H b (axisClass i.val)).toAdd
  have inj : Injective f := by
    intro i j h
    have h' := Integral.signed_eq_iff.mp h
    exact Subtype.ext (signed_axisClass_iff.mp ((Signed.map_iff (singularCoordinates H b)).mp h'))
  have eq : range f = projectedAxes H M := by
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨(f i,p i.val),(in_coordinates H hx _ _).mpr
        ⟨i.property,i.val,Signed.refl _,dvd_refl _⟩,rfl⟩
    · rintro _ ⟨⟨_,d⟩,⟨v,rfl,hv⟩,rfl⟩
      obtain ⟨hd,i,hi,hdiv⟩ := (hx.detect_iff _ _).mp hv
      have hs := hi.map (H.iso M)
      rw [MulEquiv.apply_symm_apply] at hs
      exact ⟨⟨i,hd.trans (Nat.le_of_dvd (hp i) hdiv)⟩,Integral.signed_eq_iff.mpr hs.symm⟩
  have eq' : {i | p i = 1} = {i | ¬2 ≤ p i} := by
    ext i
    simp only [mem_ofPred_eq]
    have := hp i
    omega
  rw [← eq,← Nat.card_congr (Equiv.ofInjective f inj)]
  have eq'' := congrArg (fun A : Set (Fin m) => Nat.card A) eq'
  change Nat.card {i // p i = 1} = Nat.card {i // ¬2 ≤ p i} at eq''
  rw [eq'',Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    Fintype.card_fin]

end Brunnian.Integral.Recovery
