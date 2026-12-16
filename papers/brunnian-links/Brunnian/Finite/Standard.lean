module

public import Brunnian.Finite.Boundary
public import Brunnian.Links.Recognition

/-!
# Finite covers of the standard models

An embedding inducing an isomorphism on fundamental groups lifts to the
corresponding cover with the same degree. We retain the rank and the
actual embedding into the cover of the target.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

variable {M N T : Four} {m d : ℕ}

theorem Cover.push (p : Cover T M) (hp : p.Degree d) (a : Emb M N)
    (ha : Bijective a.π) (C : CoverInputs) :
    ∃ (U : Four) (q : Cover U N) (b : Emb T U), q.Degree d ∧
      EqOn (q.f ∘ b.f) (a.f ∘ p.f) T.pts ∧ q.π.comp b.π = a.π.comp p.π ∧ Bijective b.π := by
  obtain ⟨hi,hj⟩ := Branched.indexTheorem (SmoothCoverOn.of_cover p hp) p.induced
  have hidx := (Subgroup.index_map_of_bijective ha p.π.range).trans hj
  have hd := p.degree_pos hp
  obtain ⟨U,q,⟨e,hq⟩,hr⟩ := C.classify N _ ⟨hidx.symm ▸ hd.ne'⟩
  have he := (Branched.indexTheorem (SmoothCoverOn.of_cover q hq) q.induced).2
  have ed : e = d := he.symm.trans ((congrArg Subgroup.index hr).trans hidx)
  rw [ed] at hq
  have h : p.π.range = q.π.range.comap a.π := by
    rw [hr,Subgroup.comap_map_eq_self_of_injective ha.1]
  obtain ⟨b,heq,hb⟩ := embedPullback a q (SmoothCoverOn.of_cover p hp) p.induced h
  exact ⟨U,q,b,hq,heq,hb,q.iso_of_square (C.injective q) a ha b _ hi hb h⟩

/-- Every connected finite cover is diffeomorphic to an embedded
submanifold of a connected sum, with injective fundamental group. -/
def StandardCovers (M : Four) : Prop :=
  ∀ {T : Four} (p : Cover T M), p.FinitelySheeted → FitsJ T

namespace StandardCovers

theorem of_isJ (P : MorseInputs) (h : IsJ m M) : StandardCovers M := by
  rintro T p ⟨_,hp⟩
  exact FitsJ.of_isJ (cover_isJ P p hp h)

theorem pullback (h : StandardCovers N) (a : Emb M N) (ha : Bijective a.π)
    (C : CoverInputs) : StandardCovers M := by
  rintro T p ⟨d,hp⟩
  obtain ⟨U,q,b,hq,_,_,hb⟩ := p.push hp a ha C
  exact (h q ⟨d,hq⟩).pullback b hb.1

theorem different (h : StandardCovers M) (nt : ¬ FitsJ T)
    {U : Four} (q : Cover U M) (hq : q.FinitelySheeted) : ¬ Diffeomorphic T.pts U.pts :=
  fun e => nt ((h q hq).congr e)

end StandardCovers

theorem LinkData.standard_covers {ι : Type} [Finite ι] (U : LinkData ι) (R : RecognitionInputs)
    (C : CoverInputs)
    (un : Spanned U.L (sphere 4)) :
    StandardCovers U.X ∧ StandardCovers U.O ∧ StandardCovers U.Y := by
  have hy : StandardCovers U.Y := StandardCovers.of_isJ R.morse (U.standard R un).1
  obtain ⟨k,hk,_⟩ := U.in_surgery R.basis.surgery R.std
  have hx : StandardCovers U.X := hy.pullback k hk C
  obtain ⟨A,i,_,hi,_,bi,_⟩ := R.product.collar U.X
  have he := (U.collar R.link).1.symm
  rw [← hi] at he
  obtain ⟨j,_,bj⟩ := Emb.of_diffeomorphic U.O A he
  exact ⟨hx,hx.pullback (i.comp j) (bi.comp bj) C,hy⟩

end Brunnian
