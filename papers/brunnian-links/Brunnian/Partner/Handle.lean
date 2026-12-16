module

public import Brunnian.Partner.Layout

/-! # Including the open handle in its compactification -/

@[expose] public section
noncomputable section

namespace Brunnian.Partner

open Set Function

theorem shrink_iso {I : Four} (std : HandleFacts) (hI : I.pts = int4 handle)
    (j : Emb I I) (hj : j.f = fiberBall 0 (1/2)) : Bijective j.π := by
  have hm (t : unitInterval) (x : I.pts) :
      fiberBall 0 ((1-t.val)/2 + t.val) x.val ∈ I.pts := by
    rcases eq_or_lt_of_le t.property.2 with h | h
    · simp only [h, sub_self, zero_div, zero_add, fiberBall_zero_one, id_eq]
      exact x.property
    · have hp : 0 ≤ t.val := t.property.1
      have g : IsEmb (fiberBall 0 ((1-t.val)/2+t.val)) handle (int4 handle) :=
        fiberBall_inside std (by linarith) (by rw [abs_zero]; linarith)
      exact hI.ge (g.maps (inside_subset (hI.le x.property)))
  apply iso_of_homotopic_id
  refine ⟨⟨⟨fun z => ⟨_, hm z.1 z.2⟩, ?_⟩, ?_, ?_⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    have hcoord : Continuous (fun a : unitInterval × I.pts => a.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    by_cases hk : k.val < 2
    · simpa [fiberBall, hk] using hcoord
    · simp [fiberBall, hk]
      fun_prop
  · intro x
    apply Subtype.ext
    change fiberBall 0 ((1-(0 : ℝ))/2+0) x.val = j.f x.val
    simp [hj]
  · intro x
    apply Subtype.ext
    change fiberBall 0 ((1-(1 : ℝ))/2+1) x.val = x.val
    simp

theorem open_handle_iso {I H : Four} (std : HandleFacts) (hI : I.pts = int4 handle)
    (hH : H.pts = handle) (j : Emb I H) (hj : j.f = id) : Bijective j.π := by
  have hs : IsEmb (fiberBall 0 (1/2)) H.pts I.pts := by
    rw [hH, hI]
    exact fiberBall_inside std (by norm_num) (by norm_num)
  let k := Emb.ofMap H I hs
  have hk : Bijective (k.comp j).π :=
    shrink_iso std hI _ (by change fiberBall 0 (1/2) ∘ j.f = _; rw [hj, comp_id])
  have hq : Bijective (j.comp k).π :=
    fiberBall_iso hH _ (c := 0) (r := 1/2)
      (by change j.f ∘ fiberBall 0 (1/2) = _; rw [hj, id_comp]) (by norm_num) (by norm_num)
  refine ⟨fun _ _ h => hk.1 (congrArg k.π h), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hq.2 y
  exact ⟨k.π x, hx⟩

theorem into_closed_handle (std : HandleFacts) {A H : Four} (model : H.pts = handle)
    (h : IntoHandle A) :
    ∃ a : Emb A H, MapsTo a.f A.pts (int4 H.pts) ∧ Bijective a.π := by
  obtain ⟨U, i, ⟨g, hg⟩, hi⟩ := h
  obtain ⟨I, hI⟩ := model_image hg
  have hg' : IsDiff g U.pts I.pts := by rw [hI]; exact hg
  let p := Emb.ofMap U I hg'.toIsEmb
  let j := Emb.incl I H (hI.le.trans (inside_subset.trans model.ge))
  have hj := open_handle_iso std hI model j rfl
  refine ⟨j.comp (p.comp i), ?_, hj.comp ((p.bijective hg').comp hi)⟩
  intro x hx
  change g (i.f x) ∈ int4 H.pts
  rw [model]
  exact hg.maps (i.emb.maps hx)

end Brunnian.Partner

