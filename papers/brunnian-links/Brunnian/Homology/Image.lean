module

public import Brunnian.Homology.Main
public import Brunnian.Homology.Independence

/-!
# Equalities and inclusions of the signed sets

Here the comparison maps are induced by the actual smooth maps on singular
homology. Neither surjectivity nor injectivity of the homology comparison
is an extra premise.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Multiplicative

variable {M N : Four}

theorem Emb.integral_bijective (j : Emb M N) (H : FirstHurewicz) (hj : Bijective j.π) :
    Bijective j.integral := by
  let e := ((H.iso M).symm.trans (j.equiv hj).abelianizationCongr).trans (H.iso N)
  have f (v : M.H₁) : j.integral v = (e (ofAdd v)).toAdd := by
    simpa using! H.map j ((H.iso M).symm (ofAdd v))
  rw [funext f]
  exact (toAdd.bijective.comp e.bijective).comp ofAdd.bijective

namespace Integral

/-- The literal image of the set of pairs under the induced map. -/
def push (j : Emb M N) (D : Set (Set M.H₁ × ℕ)) : Set (Set N.H₁ × ℕ) :=
  (fun z => (j.integral '' z.1,z.2)) '' D

theorem push_iff (H : FirstHurewicz) (j : Emb M N) (hj : Bijective j.π) :
    cyclic H N ⊆ push j (cyclic H M) ↔
      ∀ v : M.H₁, ∀ d : ℕ, (signed (j.integral v),d) ∈ cyclic H N →
        (signed v,d) ∈ cyclic H M := by
  have bj := j.integral_bijective H hj
  constructor
  · intro h v d hd
    obtain ⟨⟨B,k⟩,hb,e⟩ := h hd
    change (j.integral '' B,k) = (signed (j.integral v),d) at e
    obtain ⟨eg,rfl⟩ := Prod.mk.inj e
    have eb : B = signed v := Set.image_injective.mpr bj.injective
      (eg.trans (by simp [signed]))
    rwa [← eb]
  · rintro h ⟨A,d⟩ ⟨w,rfl,hw⟩
    obtain ⟨v,rfl⟩ := bj.surjective w
    exact ⟨(signed v,d),h v d (mem_cyclic H |>.mpr hw),by simp [signed]⟩

theorem image (H : FirstHurewicz) (j : Emb M N) (hj : IsDiff j.f M.pts N.pts) :
    push j (cyclic H M) = cyclic H N := by
  refine Subset.antisymm ?_ ((push_iff H j (j.bijective hj)).mpr
    fun _ _ => (invariant H j hj).mpr)
  rintro _ ⟨⟨B,d⟩,⟨v,rfl,hv⟩,rfl⟩
  simpa [signed] using (invariant H j hj).mp ((mem_cyclic H).mpr hv)

theorem subset_image (H : FirstHurewicz) (P : PullbackInputs) (j : Emb M N)
    (hj : Bijective j.π) (ho : Orientable M.pts) : cyclic H N ⊆ push j (cyclic H M) :=
  (push_iff H j hj).mpr (restriction H P j hj ho)

end Integral
end Brunnian
