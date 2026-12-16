module

public import Brunnian.Relative.DiskLink
public import Brunnian.Relative.Axis
public import Brunnian.Cyclic.Transport

/-!
# The target of rank m for the standard disk link
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative
open Set Function

variable {ι : Type} {Δ : ι → Region} {Z : Four}

/-- Keep the rank and the isomorphism when passing to the standard capped surgery. -/
theorem standard_target [Finite ι] (P : AxisChoice) (c : StandardChart Δ)
    (hd : Diffeomorphic (int4 Z.pts) (openDisks Δ)) :
    ∃ N : Four, IsJ (Nat.card ι) N ∧ (∃ i : Emb Z N, Bijective i.π) ∧
      ∀ I : Four, I.pts = int4 Z.pts → ∃ j : Emb I N, Bijective j.π := by
  let R := P.recognition
  obtain ⟨U,hU⟩ := link_of_system R.link c.unlink.system
  have un : Spanned U.L (sphere 4) := by rw [hU]; exact c.unlink
  have hY := (U.standard R un).1
  obtain ⟨k,bk,_⟩ := U.in_surgery R.basis.surgery R.std
  obtain ⟨v,bv⟩ := U.open_to_compact R.link R.product
  obtain ⟨B,j,_,hb,_,bj⟩ := front_group P c.positive hU
  obtain ⟨F,i,_,hF,_,bi,_⟩ := R.product.collar B
  obtain ⟨G,_,r,hG,_,_,br⟩ := R.product.collar Z
  obtain ⟨f,_,bf⟩ := Emb.of_diffeomorphic G F (by
    rw [hG,hF,hb]
    exact hd.trans ⟨_,c.original_complement⟩)
  let e := k.comp (v.comp (j.comp (i.comp (f.comp r))))
  have be : Bijective e.π := bk.comp (bv.comp (bj.comp (bi.comp (bf.comp br))))
  refine ⟨U.Y,hY,⟨e,be⟩,fun I hI => ?_⟩
  obtain ⟨l,_,bl⟩ := interior_inclusion Z R.product hI
  exact ⟨e.comp l,be.comp bl⟩

end Brunnian.Relative
