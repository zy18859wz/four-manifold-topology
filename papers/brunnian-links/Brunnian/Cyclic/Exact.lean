module

public import Brunnian.Cyclic.Obstruction
public import Brunnian.Algebra.Spectrum

/-!
# Exact spectra, in coordinates and as sets of pairs

Mutual embeddings inducing fundamental group isomorphisms identify the
invariant, provided there are only finitely many classes at each fixed
degree on one side. This lets us keep the inclusion of a compact exterior
in the literal open complement. No unidentified diffeomorphism of collars
is required to act trivially on meridians.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {m : ℕ} {M N : Four} {p : Fin m → ℕ}
    {b : FreeGroup (Fin m) ≃* M.π} {v : HOne M} {d : ℕ}

abbrev FreeH (m : ℕ) := Group.Abelianization (FreeGroup (Fin m))

def ExactSpectrum (M : Four) (b : FreeGroup (Fin m) ≃* M.π) (p : Fin m → ℕ) : Prop :=
  ∀ (v : FreeH m) (d : ℕ), Detects M (b.abelianizationCongr v) d ↔ axisSpectrum p v d

/-- The set on the right hand side of the display in Theorem 4.4. -/
def divisorPairs {G : Type} [Group G] (x : Fin m → G) (p : Fin m → ℕ) :
    Set (Set G × ℕ) :=
  {z | 2 ≤ z.2 ∧ ∃ i, z.1 = signedClass (x i) ∧ z.2 ∣ p i}

theorem signedClass_eq_iff {G : Type} [Group G] {x y : G} :
    signedClass x = signedClass y ↔ Signed x y := by
  constructor
  · intro h
    have he : x ∈ signedClass y := h ▸ (show x ∈ signedClass x by simp [signedClass])
    simpa [signedClass,Signed] using he
  · rintro (rfl | rfl)
    · rfl
    · simp [signedClass,Set.pair_comm]

abbrev homologyBasis (b : FreeGroup (Fin m) ≃* M.π) (i : Fin m) : HOne M :=
  Group.Abelianization.of (b (FreeGroup.of i))

namespace ExactSpectrum

theorem detect_iff (h : ExactSpectrum M b p) (v : HOne M) (d : ℕ) :
    Detects M v d ↔ 2 ≤ d ∧ ∃ i, Signed v (homologyBasis b i) ∧ d ∣ p i := by
  obtain ⟨w,rfl⟩ := b.abelianizationCongr.surjective v
  rw [h]
  exact and_congr_right fun _ => exists_congr fun i =>
    and_congr_left fun _ => (Signed.map_iff b.abelianizationCongr).symm

theorem formula (h : ExactSpectrum M b p) :
    cyclicSurgery M = divisorPairs (homologyBasis b) p := by
  ext ⟨s,d⟩
  constructor
  · rintro ⟨v,hv,hd⟩
    obtain ⟨hd,i,hi,hdiv⟩ := (h.detect_iff v d).mp hd
    exact ⟨hd,i,hv.trans (signedClass_eq_iff.mpr hi),hdiv⟩
  · rintro ⟨hd,i,hi,he⟩
    exact ⟨homologyBasis b i,hi,(h.detect_iff _ _).mpr ⟨hd,i,Signed.refl _,he⟩⟩

theorem finite (h : ExactSpectrum M b p) (d : ℕ) :
    {v : HOne M | Detects M v d}.Finite := by
  have f := finite_range (homologyBasis b)
  apply (f.union (f.image Inv.inv)).subset
  intro x hx
  obtain ⟨_,i,hi,_⟩ := (h.detect_iff x d).mp hx
  rcases hi with rfl | rfl
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨_,⟨i,rfl⟩,rfl⟩

theorem at_axis (h : ExactSpectrum M b p) (i : Fin m) :
    (signedClass (homologyBasis b i),d) ∈ cyclicSurgery M ↔ 2 ≤ d ∧ d ∣ p i := by
  rw [mem_cyclicSurgery]
  exact (h (axisClass i) d).trans (axisSpectrum_at_axisClass i)

theorem greatest (h : ExactSpectrum M b p) (i : Fin m) (hi : 2 ≤ p i) :
    IsGreatest {d | (signedClass (homologyBasis b i),d) ∈ cyclicSurgery M} (p i) := by
  refine ⟨(h.at_axis i).mpr ⟨hi,dvd_refl _⟩,?_⟩
  intro d hd
  exact Nat.le_of_dvd (by omega) ((h.at_axis i).mp hd).2

theorem invisible (h : ExactSpectrum M b p) (i : Fin m) (hi : 0 < p i) :
    (¬∃ d, (signedClass (homologyBasis b i),d) ∈ cyclicSurgery M) ↔ p i = 1 := by
  rw [← axisSpectrum_unseen_iff i hi]
  exact not_congr (exists_congr (fun d => mem_cyclicSurgery.trans (h (axisClass i) d)))

end ExactSpectrum

theorem Emb.hOne_basis (a : Emb M N) (ha : Bijective a.π)
    (b : FreeGroup (Fin m) ≃* M.π) (v : FreeH m) :
    a.hOne (b.abelianizationCongr v) = (b.trans (a.equiv ha)).abelianizationCongr v := by
  rw [← Group.abelianizationCongr_trans]
  rfl

theorem mutual_detects (P : RestrictionInputs) (a : Emb M N) (k : Emb N M)
    (ha : Bijective a.π) (hk : Bijective k.π) (ho : Orientable M.pts)
    (hf : {x : HOne M | Detects M x d}.Finite) :
    Detects M v d ↔ Detects N (a.hOne v) d := by
  refine ⟨fun hv => ?_,restrict_detects P a ha ho⟩
  let e := (a.equiv ha).abelianizationCongr.trans (k.equiv hk).abelianizationCongr
  have on' := P.dimension.orient k ho
  have hm : MapsTo e.symm {x : HOne M | Detects M x d} {x | Detects M x d} := by
    intro x hx
    apply restrict_detects P a ha ho
    apply restrict_detects P k hk on'
    change Detects M (e (e.symm x)) d
    rwa [e.apply_symm_apply]
  have hb := (hf.injOn_iff_bijOn_of_mapsTo hm).mp e.symm.injective.injOn
  obtain ⟨x,hx,he⟩ := hb.surjOn (show v ∈ {x | Detects M x d} from hv)
  apply restrict_detects P k hk on'
  change Detects M (e v) d
  rwa [← he,e.apply_symm_apply]

/-- Exactness transfers along the *given* forward embedding. The reverse
embedding is only used to prove surjectivity on each finite fiber. -/
theorem ExactSpectrum.mutual (h : ExactSpectrum M b p) (P : RestrictionInputs)
    (a : Emb M N) (k : Emb N M) (ha : Bijective a.π) (hk : Bijective k.π)
    (ho : Orientable M.pts) : ExactSpectrum N (b.trans (a.equiv ha)) p := by
  intro v d
  rw [← a.hOne_basis ha]
  exact (mutual_detects P a k ha hk ho (h.finite d)).symm.trans (h v d)

end Brunnian
