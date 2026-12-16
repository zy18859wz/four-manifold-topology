module

public import Brunnian.Framing.Lift

/-!
# Exact images of the normal loops in the corrected framing

The same basing on a face works for all peripheral elements, and
the same target basing works for all faces. The chosen centers
and the basepoint on the compact exterior are arbitrary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open scoped ContinuousMap

variable {n m : ℕ} {L : Link n m} (T : AppendixTube.Tubes L)

def PositiveBasis (f : C(T.X,Rose m)) (b : T.X) (u : Fin m → S n) : Prop :=
  ∃ (q : mk (f b) ≅ mk (vertex m)) (e : FreeGroup (Fin m) ≃* FundamentalGroup T.X b),
    Bijective (basedAction f q) ∧
    (∀ i, basedAction f q (e (FreeGroup.of i)) = loopClass (roseLoop i)) ∧
    ∀ i, ∃ β : Path b (T.face i (u i,1)),
      e (FreeGroup.of i) = (basing β).conj (loopClass (T.meridian i (u i))) ∧
      L.SmoothMeridian (T.incl b) i (T.π b (e (FreeGroup.of i))) ∧
      ∀ v, basedAction f q (basedAction (T.face i) (basing β) v) =
        basedAction (project n i) (atVertex (u i) i) v

theorem positive_basis (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m))
    (p : ∀ i, ((d.f.comp T.incl).comp (T.face i)).Homotopic (project n i))
    (b : T.X) (u : Fin m → S n) : PositiveBasis T (d.f.comp T.incl) b u := by
  let f := d.f.comp T.incl
  obtain ⟨q,hq,h⟩ := compact_map T d hn w b u
  obtain ⟨χ,hχ⟩ := rose_basis m
  let φ := MulEquiv.ofBijective (basedAction f q) hq
  let e := χ.symm.trans φ.symm
  have v (i) : basedAction f q (e (FreeGroup.of i)) = loopClass (roseLoop i) := by
    change φ (φ.symm (χ.symm (FreeGroup.of i))) = _
    rw [φ.apply_symm_apply]
    exact χ.symm_apply_eq.mpr (hχ i).symm
  refine ⟨q,e,hq,v,fun i => ?_⟩
  obtain ⟨s,_⟩ := h i
  obtain ⟨r,hr⟩ := compare_actions (p i) (atVertex (u i) i)
  obtain ⟨β,hβ⟩ := lift_comparison hq.2 r s
  have k (a) : basedAction f q (basedAction (T.face i) (basing β) a) =
      basedAction (project n i) (atVertex (u i) i) a := by
    rw [← action_comp,← hr]
    erw [hβ]
  have he : e (FreeGroup.of i) = (basing β).conj (loopClass (T.meridian i (u i))) := by
    apply hq.1
    exact (v i).trans ((k (normal (u i))).trans (projected_normal (u i) i)).symm
  exact ⟨β,he,by rw [he]; exact T.smoothMeridian hn i (u i) β,k⟩

end Brunnian.Framing
