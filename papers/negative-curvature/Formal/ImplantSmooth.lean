module

public import Formal.Implant
public import Formal.Classes
public import Formal.LocalSmooth

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff Manifold

namespace Niu

local notation "I₄" => 𝓘(ℝ,Euc4)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) I₄)
local notation "K" => 𝓘(ℝ,ℝ × Strip)

/-- A local smooth parameterization upstairs, with its agreement on the tube. -/
structure SmoothPatch {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (e : V → M) (p : Strip → M) : Prop extends Patch e where
  loc : IsLocalDiffeomorph 𝓘(ℝ,Strip) I₄ ∞ p
  compat : ∀ w : W, p (inc w) = e (proj w)

namespace SmoothPatch

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
  {e : V → M} {p : Strip → M} (a : SmoothPatch e p)

include a in
theorem lift_inside {z : Strip} (h : ‖z.2‖ < 1) :
    ∃ q : M → Strip, ContMDiffAt I₄ 𝓘(ℝ,Strip) ∞ q (p z) ∧
      ∀ᶠ y in 𝓝 (p z), p (q y) = y ∧ ‖(q y).2‖ ≤ 1 := by
  have H := a.loc z
  refine ⟨H.localInverse,H.contMDiffAt_localInverse,?_⟩
  have hc : ContinuousAt (fun y => ‖(H.localInverse y).2‖) (p z) :=
    H.continuousAt_localInverse.snd.norm
  have hl : ‖(H.localInverse (p z)).2‖ < 1 := by
    rw [H.localInverse_left_inv H.localInverse_mem_target]
    exact h
  filter_upwards [H.localInverse_eventuallyEq_right, hc.eventually (gt_mem_nhds hl)] with y hy hy'
  exact ⟨hy,le_of_lt hy'⟩

include a in
theorem prod_param : ContMDiff K J ∞ (fun z : ℝ × Strip => (z.1,p z.2)) :=
  contDiff_fst.contMDiff.prodMk (a.loc.contMDiff.comp contDiff_snd.contMDiff)

include a in
theorem glue_inside {F : ℝ × M → ℝ × M} {G : ℝ × Strip → ℝ × Strip}
    (hs : ContDiffOn ℝ ∞ G (cylinder Strip))
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Strip, ‖z.2‖ ≤ 1 →
      F (t,p z) = ((G (t,z)).1,p (G (t,z)).2))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : Strip} (hz : ‖z.2‖ < 1) :
    ContMDiffWithinAt J J ∞ F (cylinder M) (t,p z) := by
  obtain ⟨q,hq,hqi⟩ := a.lift_inside hz
  let L : ℝ × M → ℝ × Strip := fun u => (u.1,q u.2)
  have hL : ContMDiffAt J K ∞ L (t,p z) :=
    contMDiffAt_fst.prodMk_space (hq.comp (t,p z) contMDiffAt_snd)
  have hm : MapsTo L (cylinder M) (cylinder Strip) := fun _ h => ⟨h.1,trivial⟩
  have ht' : (t,p z) ∈ cylinder M := ⟨ht,trivial⟩
  have h := ((a.prod_param.comp_contMDiffOn hs.contMDiffOn)
    (L (t,p z)) (hm ht')).comp _ hL.contMDiffWithinAt hm
  apply h.congr_of_eventuallyEq_of_mem _ ht'
  have hy : ∀ᶠ u : ℝ × M in 𝓝[cylinder M] (t,p z),
      p (q u.2) = u.2 ∧ ‖(q u.2).2‖ ≤ 1 :=
    (continuous_snd.continuousWithinAt : ContinuousWithinAt Prod.snd (cylinder M)
      (t,p z)).eventually hqi
  filter_upwards [hy, self_mem_nhdsWithin] with u hu hum
  have hx := he u.1 hum.1 (q u.2) hu.2
  rw [hu.1,Prod.mk.eta] at hx
  exact hx

variable [T2Space M]

include a in
/-- Product chart gluing on the closed time interval. The local equation is needed
only over the closed tube. Beyond a smaller compact tube the map is locally the identity. -/
theorem glue {F : ℝ × M → ℝ × M} {G : ℝ × Strip → ℝ × Strip}
    (hs : ContDiffOn ℝ ∞ G (cylinder Strip))
    (hc : ∃ r : ℝ, r < 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Strip,
      r ≤ ‖z.2‖ → G (t,z) = (t,z))
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Strip, ‖z.2‖ ≤ 1 →
      F (t,p z) = ((G (t,z)).1,p (G (t,z)).2))
    (ho : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ range e, F (t,x) = (t,x)) :
    ContMDiffOn J J ∞ F (cylinder M) := by
  obtain ⟨r,hr,hc⟩ := hc
  let A := {v : V | ‖v.2.val‖ ≤ r}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hcA : IsClosed (e '' A) := (hA.isCompact.image a.emb.continuous).isClosed
  have fix (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : M) (hx : x ∉ e '' A) :
      F (t,x) = (t,x) := by
    by_cases h : x ∈ range e
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨w,rfl⟩ := proj_surjective v
      have h' : r ≤ ‖(inc w).2‖ := le_of_not_gt (fun l => hx ⟨proj w,l.le,rfl⟩)
      rw [← a.compat, he t ht (inc w) (disk_le _), hc t ht _ h']
    · exact ho t ht x h
  rintro ⟨t,x⟩ h
  by_cases hx : x ∈ e '' A
  · obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := proj_surjective v
    rw [← a.compat]
    exact a.glue_inside hs he h.1 (lt_of_le_of_lt hv hr)
  · apply (contMDiff_id.contMDiffOn (s := cylinder M) (t,x) h).congr_of_eventuallyEq_of_mem _ h
    have hh : ∀ᶠ u : ℝ × M in 𝓝[cylinder M] (t,x), u.2 ∉ e '' A :=
      (continuous_snd.continuousWithinAt : ContinuousWithinAt Prod.snd (cylinder M)
        (t,x)).eventually (hcA.compl_mem_nhds hx)
    filter_upwards [hh, self_mem_nhdsWithin] with u hu hum
    exact fix u.1 hum.1 u.2 hu

theorem implant_on_strip (f : ↥Rel) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    a.toPatch.implant f (p z) = p (preferred f z) := by
  let w := asW z hz
  change a.toPatch.implant f (p (inc w)) = p (preferred f (inc w))
  rw [preferred_inc,a.compat,a.compat,a.toPatch.implant_on,proj_liftW]

theorem implant_track (h : ℝ → RS) (hh : SmJoint h) :
    ContMDiffOn J J ∞ (fun z : ℝ × M => (z.1,a.toPatch.implant (h z.1).val z.2))
      (cylinder M) := by
  apply a.glue (G := fun z : ℝ × Strip => (z.1,preferred (h z.1).val z.2))
  · exact contDiff_fst.contDiffOn.prodMk hh.sm
  · obtain ⟨r,hr,hc⟩ := hh.collar
    exact ⟨r,hr,fun t ht z hz => Prod.ext rfl (hc t ht z hz)⟩
  · intro t _ z hz
    exact Prod.ext rfl (a.implant_on_strip _ z hz)
  · intro t _ x hx
    exact Prod.ext rfl (a.toPatch.implant_off _ hx)

theorem implant_sm_path (h : ℝ → RS) (hh : SmoothPath (fun t => preferred (h t).val)) :
    ContMDiffOn J I₄ ∞ (fun z : ℝ × M => a.toPatch.implant (h z.1).val z.2) (cylinder M) ∧
    ContMDiffOn J I₄ ∞ (fun z : ℝ × M => (a.toPatch.implant (h z.1).val).symm z.2)
      (cylinder M) := by
  refine ⟨contMDiff_snd.comp_contMDiffOn (a.implant_track h hh),?_⟩
  have hj : SmJoint h := hh
  have hi := contMDiff_snd.comp_contMDiffOn (a.implant_track _ (SmJoint.inv hj))
  simpa only [Function.comp_def,Subgroup.coe_inv,map_inv,Homeomorph.inv_def] using hi

theorem implant_sm (f : RS) :
    ContMDiff I₄ I₄ ∞ (a.toPatch.implant f.val) ∧
    ContMDiff I₄ I₄ ∞ (a.toPatch.implant f.val).symm := by
  have ht := a.implant_sm_path (fun _ => f) (SmJoint.const f)
  have hc : ContMDiff I₄ J ∞ (fun x : M => ((0 : ℝ),x)) := contMDiff_const.prodMk contMDiff_id
  have hm (x : M) : ((0:ℝ),x) ∈ cylinder M := ⟨⟨le_rfl,zero_le_one⟩,trivial⟩
  exact ⟨ht.1.comp_contMDiff hc hm,ht.2.comp_contMDiff hc hm⟩

end SmoothPatch

end Niu
