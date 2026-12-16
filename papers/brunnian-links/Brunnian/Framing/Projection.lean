module

public import Brunnian.Framing.Positive
public import Brunnian.Framing.Classification
public import Brunnian.AppendixTube.Reparam

/-!
# Simultaneous boundary projections

Choose the normal sign, then an integer twist when the link
components are circles. These changes fix the cores and preserve
every tube. In the resulting coordinates the restriction to each
face is homotopic to the projection onto its own circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open scoped ContinuousMap

variable {n m : ℕ} {L : Link n m}

theorem corrected_projection (cl : RoseUniqueness) (i : Fin m)
    {f : C(S 1 × Circle,Rose m)} (h : Positive f start i) :
    ∃ k : ℤ, (f.comp (twist k)).Homotopic (project 1 i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨χ,hχ⟩ := rose_basis m
  let ψ := χ.toMonoidHom.comp (basedAction f p)
  have he : ψ (normal start) = FreeGroup.of i :=
    (congrArg χ hp).trans (hχ i)
  obtain ⟨k,h₁,h₂⟩ := adjust_longitude ψ he
  obtain ⟨q,hq⟩ := precompose f (twist k) (twist_fiber k 1) p
  refine ⟨k,low_projection cl i (f.comp (twist k)) q ?_ ?_⟩
  · rw [hq]
    exact χ.injective (h₁.trans (hχ i).symm)
  · rw [hq]
    exact χ.injective (h₂.trans (map_one χ).symm)

theorem projection_frame (cl : RoseUniqueness) (T : AppendixTube.Tubes L)
    (d : MeridianMap L) (hn : 1 ≤ n) (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m))
    (i : Fin m) :
    ∃ a : Frame n, ((onFace T d i).comp a.boundary).Homotopic (project n i) := by
  by_cases h : n = 1
  · subst n
    obtain ⟨a,ha⟩ := normalize_face T d hn w i start
    obtain ⟨k,hk⟩ := corrected_projection cl i ha
    exact ⟨(Frame.rotate k).thenFrame a,hk⟩
  obtain ⟨a,p,hp⟩ := normalize_face T d hn w i (pole n)
  exact ⟨a,high_projection cl (by omega) (pole n) i _ p hp⟩

theorem onFace_change (T : AppendixTube.Tubes L) (d : MeridianMap L) (i : Fin m)
    (a : Fin m → Frame n) :
    onFace (change T a) d i = (onFace T d i).comp (a i).boundary := by
  unfold onFace landing
  rw [change_face]
  rfl

theorem simultaneous (cl : RoseUniqueness) (T : AppendixTube.Tubes L)
    (d : MeridianMap L) (hn : 1 ≤ n) (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) :
    ∃ a : Fin m → Frame n, ∀ i, (onFace (change T a) d i).Homotopic (project n i) := by
  choose a ha using projection_frame cl T d hn w
  exact ⟨a,fun i => by rw [onFace_change]; exact ha i⟩

theorem projections (cl : RoseUniqueness) (T : AppendixTube.Tubes L) (ht : T.Smooth)
    (d : MeridianMap L) (hn : 1 ≤ n) (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) :
    ∃ R : AppendixTube.Tubes L, R.Smooth ∧ R.exterior = T.exterior ∧
      (∀ i, R.tube i = T.tube i) ∧
      ∀ i, ((d.f.comp R.incl).comp (R.face i)).Homotopic (project n i) := by
  obtain ⟨a,ha⟩ := simultaneous cl T d hn w
  exact ⟨change T a,change_embedding ht a,same_exterior T a,same_tube T a,ha⟩

end Brunnian.Framing
