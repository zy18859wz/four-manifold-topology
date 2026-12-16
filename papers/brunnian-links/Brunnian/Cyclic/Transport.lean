module

public import Brunnian.Cyclic.Exact
public import Brunnian.Links.Recognition

/-!
# Transport of exactness across collars and open complements
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {m : ℕ} {M N : Four} {p : Fin m → ℕ}
    {b : FreeGroup (Fin m) ≃* M.π} {v : FreeH m}

theorem Emb.hOne_inverse_basis (j : Emb N M) (hj : Bijective j.π)
    (b : FreeGroup (Fin m) ≃* M.π) (v : FreeH m) :
    j.hOne ((b.trans (j.equiv hj).symm).abelianizationCongr v) = b.abelianizationCongr v := by
  have he : (b.trans (j.equiv hj).symm).trans (j.equiv hj) = b := by
    apply MulEquiv.ext
    intro x
    simp only [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  rw [j.hOne_basis hj,he]

theorem ExactSpectrum.mutual_inverse (h : ExactSpectrum M b p) (P : RestrictionInputs)
    (j : Emb N M) (k : Emb M N) (hj : Bijective j.π) (hk : Bijective k.π)
    (ho : Orientable M.pts) : ExactSpectrum N (b.trans (j.equiv hj).symm) p := by
  intro v d
  have e := h.mutual P k j hk hj ho
  rw [mutual_detects P j k hj hk (P.dimension.orient j ho) (e.finite d),
    j.hOne_inverse_basis hj]
  exact h v d

theorem ExactSpectrum.interior (h : ExactSpectrum M b p) (P : RestrictionInputs)
    (Q : ProductInputs) (ho : Orientable M.pts) (j : Emb N M)
    (hj : Bijective j.π) (hn : N.pts = int4 M.pts) :
    ExactSpectrum N (b.trans (j.equiv hj).symm) p := by
  obtain ⟨I,_,r,hi,_,_,br⟩ := Q.collar M
  obtain ⟨t,_,bt⟩ := Emb.of_diffeomorphic I N (by rw [hi,hn])
  exact h.mutual_inverse P j (t.comp r) hj (bt.comp br) ho

/-- In particular, *any* pointed model of the interior is allowed. -/
theorem interior_inclusion (M : Four) (Q : ProductInputs) (hn : N.pts = int4 M.pts) :
    ∃ j : Emb N M, j.f = id ∧ Bijective j.π := by
  obtain ⟨I,i,_,hi,hi',bi,_⟩ := Q.collar M
  let k := Emb.incl N I (hn.trans hi.symm).le
  have bk : Bijective k.π := k.bijective (by
    change IsDiff id N.pts I.pts
    rw [hi,hn]
    exact .id _)
  exact ⟨i.comp k,show i.f ∘ id = id by rw [hi',id_comp],bi.comp bk⟩

theorem LinkData.open_to_compact {ι : Type} [Finite ι] (D : LinkData ι)
    (P : LinkInputs) (Q : ProductInputs) :
    ∃ k : Emb D.O D.X, Bijective k.π := by
  obtain ⟨I,i,_,hi,_,bi,_⟩ := Q.collar D.X
  obtain ⟨r,_,br⟩ := Emb.of_diffeomorphic D.O I (by rw [hi]; exact (D.collar P).1.symm)
  exact ⟨i.comp r,bi.comp br⟩

theorem ExactSpectrum.open_complement {D : LinkData (Fin m)}
    {b : FreeGroup (Fin m) ≃* D.X.π} (h : ExactSpectrum D.X b p)
    (R : RecognitionInputs) (P : RestrictionInputs) (j : Emb D.X D.O) (hj : Bijective j.π) :
    ExactSpectrum D.O (b.trans (j.equiv hj)) p := by
  obtain ⟨k,hk⟩ := D.open_to_compact R.link R.product
  exact h.mutual P j k hj hk (D.oriented R.link P.dimension)

end Brunnian
