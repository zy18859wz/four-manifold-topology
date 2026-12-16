module

public import Brunnian.Bing.BarBall
public import Brunnian.Background.SphereDisks

/-!
# Prescribed attaching disks for the Bing pattern

Match the given parametrized disk with an end disk of the explicit
cylinder map on the two-sphere, correct a possible reflection, and
cone the inverse ambient map over the ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing

open Set Function NormalChart KnotUnits.Stereo BarMap

theorem BarMap.mirror_end (s : ℝ) (x : V) :
    mirror (endMap s x) = endMap s (mirror x) := by
  have ha : a (panel s (mirror x)) = a (panel s x) := by
    change (mirror x 0)^2 + (mirror x 1)^2 = x 0^2 + x 1^2
    simp [mirror]
  have hb : b (panel s (mirror x)) = b (panel s x) := rfl
  funext i
  simp only [endMap,comp_apply,bend,ha,hb]
  by_cases h : i = 0
  · subst i
    simp [mirror,panel,pt]
  have ne : i.val ≠ 0 := by omega
  simp [mirror,panel,pt,h,ne]

theorem BarMap.align (P : Brunnian.Disks.Parametrized) {f : V → V}
    (hf : IsEmb f (disk 2) (sphere 2)) {s : ℝ} (hs : s^2 = 1) :
    ∃ g, IsDiff g (sphere 2) (sphere 2) ∧ EqOn (g ∘ f) (endMap s) (disk 2) := by
  obtain ⟨S,hS,c⟩ := sphere_body (n := 2) (by decide) (by decide)
  have h := P (X := S) (k := 2) le_rfl (by decide) le_rfl isOpen_univ
  rw [Body.int_eq_of_closed c,inter_univ,hS] at h
  obtain ⟨C,_,_,H,e⟩ := h (hS ▸ S.isConnected)
    (Brunnian.Disks.system_one hf) (Brunnian.Disks.system_one (ends hs))
  rcases e () with eq | ⟨_,_,eq⟩
  · exact ⟨_,H.diff sdiff_subset,eq⟩
  · refine ⟨_,(mirror_sphere 2).comp (H.diff sdiff_subset),fun x hx => ?_⟩
    change mirror ((H.last ∘ f) x) = endMap s x
    exact (congrArg mirror (eq hx)).trans (by rw [comp_apply,mirror_end,mirror_sq])

theorem standard_ends (P : Brunnian.Disks.Parametrized) : EndSchoenflies := by
  intro f hf s hs
  obtain ⟨g,hg,e⟩ := BarMap.align P hf hs
  obtain ⟨h,hh,left,_⟩ := hg.inverse_exists
  refine ⟨_,(Cone.homeo hh.top).comp BarMap.homeo,fun x hx => ?_⟩
  change Cone.extend h (endMap s x) = f x
  rw [Cone.face h ((ends hs).maps hx),← e hx]
  exact left (hf.maps hx)

end Brunnian.Bing
