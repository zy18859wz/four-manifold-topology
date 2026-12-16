module

public import Brunnian.Homology.Meridians
public import Brunnian.Background.LoopClass

/-! # Independence from the choice of natural Hurewicz comparison -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Multiplicative

/-- Naturality on actual loops pins down every comparison up to inversion. -/
theorem FirstHurewicz.signed (H K : FirstHurewicz) (M : Four) (v : HOne M) :
    Signed (H.iso M v) (K.iso M v) := by
  obtain ⟨x,rfl⟩ := Group.Abelianization.surjective_of _ v
  obtain ⟨u,q,⟨f,_,p⟩,hx⟩ := CircleMap.based_exists M x
  obtain ⟨e,he⟩ := CircleMap.generator
  let h (A : FirstHurewicz) : Zed ≃* Multiplicative CircleMap.model.H₁ :=
    (Group.Abelianization.equivOfComm.trans e.abelianizationCongr).trans (A.iso CircleMap.model)
  have nat (A : FirstHurewicz) :
      AddMonoidHom.toMultiplicative (integralMap f) (h A zGen) =
        A.iso M (Group.Abelianization.of x) := by
    have b := A.natural f q p (Group.Abelianization.of (e zGen))
    have eq : q (e zGen) = x := (congrArg q he).trans hx
    rw [Group.Abelianization.map_of,eq] at b
    exact congrArg ofAdd b
  rw [← nat H,← nat K]
  exact (cyclic_sign (h H) (h K)).map (AddMonoidHom.toMultiplicative (integralMap f))

theorem Integral.cyclic_independent (H K : FirstHurewicz) (M : Four) :
    cyclic H M = cyclic K M := by
  have sub (I J : FirstHurewicz) : cyclic I M ⊆ cyclic J M := by
    rintro ⟨s,d⟩ ⟨v,rfl,hv⟩
    refine ⟨v,rfl,hv.congr ((Signed.map_iff (J.iso M)).mp ?_)⟩
    rw [MulEquiv.apply_symm_apply]
    have eq := I.signed J M ((I.iso M).symm (ofAdd v))
    rwa [MulEquiv.apply_symm_apply] at eq
  exact Subset.antisymm (sub H K) (sub K H)

end Brunnian
