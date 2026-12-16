module

public import Brunnian.Geometry.Smooth

/-!
# A smooth union of compatible diffeomorphisms

Both sequences cover by relative neighborhoods. The hypotheses include
agreement as maps, not just equality of the images of adjacent stages.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

def NeighborhoodCover (D : ℕ → Region) (X : Region) : Prop :=
  ∀ x ∈ X, ∃ (n : ℕ) (U : Region), IsOpen U ∧ x ∈ U ∧ X ∩ U ⊆ D n

variable {D E : ℕ → Region} {X Y : Region} {f : ℕ → V → V}

theorem NeighborhoodCover.member (h : NeighborhoodCover D X) {x : V} (hx : x ∈ X) :
    ∃ n, x ∈ D n := by
  obtain ⟨n, _, _, hu, he⟩ := h x hx
  exact ⟨n, he ⟨hx, hu⟩⟩

theorem compatible_union (mono : Monotone D) (sub : ∀ n, D n ⊆ X) (cov : NeighborhoodCover D X)
    (smooth : ∀ n, SmoothOn (f n) (D n)) (step : ∀ n, EqOn (f (n+1)) (f n) (D n)) :
    ∃ F, SmoothOn F X ∧ ∀ n, EqOn F (f n) (D n) := by
  classical
  have compat {n m : ℕ} (h : n ≤ m) : EqOn (f m) (f n) (D n) := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ i hi ih => exact ((step i).mono (mono hi)).trans ih
  choose l hl using fun x : X => cov.member x.property
  let F : V → V := fun x => if h : x ∈ X then f (l ⟨x, h⟩) x else x
  have eq (n : ℕ) : EqOn F (f n) (D n) := by
    intro x hx
    have hx' := sub n hx
    simp only [F, dite_eq_left hx']
    rcases le_total n (l ⟨x, hx'⟩) with h | h
    · exact compat h hx
    · exact (compat h (hl ⟨x, hx'⟩)).symm
  refine ⟨F, SmoothOn.of_local ?_, eq⟩
  intro x hx
  obtain ⟨n, U, hu, hxu, hs⟩ := cov x hx
  exact ⟨U, hu, hxu, ((smooth n).mono hs).congr ((eq n).mono hs)⟩

theorem union_diffeomorphic (mono : Monotone D) (sx : ∀ n, D n ⊆ X) (sy : ∀ n, E n ⊆ Y)
    (covx : NeighborhoodCover D X) (covy : NeighborhoodCover E Y)
    (hf : ∀ n, IsDiff (f n) (D n) (E n))
    (step : ∀ n, EqOn (f (n+1)) (f n) (D n)) :
    Diffeomorphic X Y := by
  choose g hg hl hr using fun n => (hf n).inverse_exists
  have inc (n : ℕ) : D n ⊆ D (n+1) := mono (Nat.le_succ _)
  have mono' : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n
    rw [← (hf n).image, ← image_congr (step n)]
    exact (image_mono (inc n)).trans (hf _).maps.image_subset
  have step' (n : ℕ) : EqOn (g (n+1)) (g n) (E n) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hf n).onto hy
    exact ((congrArg (g (n+1)) (step n hx).symm).trans (hl (n+1) (inc n hx))).trans (hl n hx).symm
  obtain ⟨F, hF, eF⟩ := compatible_union mono sx covx (fun n => (hf n).smooth) step
  obtain ⟨G, hG, eG⟩ := compatible_union mono' sy covy (fun n => (hg n).smooth) step'
  have hm : MapsTo F X Y := by
    intro x hx
    obtain ⟨n, hn⟩ := covx.member hx
    rw [eF n hn]
    exact sy n ((hf n).maps hn)
  refine ⟨F, ⟨hm, hF, G, ?_, hG.mono hm.image_subset⟩, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := covx.member hx
    rw [eF n hn, eG n ((hf n).maps hn), hl n hn]
  · intro y hy
    obtain ⟨n, hn⟩ := covy.member hy
    exact ⟨_, sx n ((hg n).maps hn), (eF n ((hg n).maps hn)).trans (hr n hn)⟩

end Brunnian.Partner

