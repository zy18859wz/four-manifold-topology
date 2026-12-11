import SurfaceConcordance.Tracks
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.ProjIcc

/-! Concatenating the source clocks and the target clocks of two actual
collared tracks. A clock on either piece may be nonmonotone. -/
noncomputable section
namespace SurfaceConcordance.Concat
open Filter Set Topology

def low (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩
def high (t : I) : I := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩

def mid := low 1
theorem join_eq : low 1 = high 0 := by apply Subtype.ext; change (1:ℝ)/2 = (0+1)/2; norm_num
theorem low_le (t : I) : low t ≤ mid := by
  change (t : ℝ) / 2 ≤ 1 / 2
  linarith [t.property.2]
theorem high_ge (t : I) : mid ≤ high t := by
  change (1:ℝ) / 2 ≤ ((t : ℝ) + 1) / 2
  linarith [t.property.1]

theorem low_lt {t : I} (ht : t < 1) : low t < mid := by
  change (t : ℝ) < 1 at ht
  change (t : ℝ) / 2 < 1 / 2
  linarith
theorem high_gt {t : I} (ht : 0 < t) : mid < high t := by
  change 0 < (t : ℝ) at ht
  change (1:ℝ) / 2 < ((t : ℝ) + 1) / 2
  linarith

def unlow (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
def unhigh (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
theorem low_cont : Continuous low := by unfold low; fun_prop
theorem high_cont : Continuous high := by unfold high; fun_prop
theorem unlow_cont : Continuous unlow :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
theorem unhigh_cont : Continuous unhigh :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
@[simp] theorem unlow_low (t : I) : unlow (low t) = t := by
  change Set.projIcc 0 1 zero_le_one (2 * ((t : ℝ) / 2)) = t
  rw [show 2 * ((t : ℝ) / 2) = t by linarith, Set.projIcc_of_mem _ t.property]
@[simp] theorem unhigh_high (t : I) : unhigh (high t) = t := by
  change Set.projIcc 0 1 zero_le_one (2 * (((t : ℝ) + 1) / 2) - 1) = t
  rw [show 2 * (((t : ℝ) + 1) / 2) - 1 = t by linarith, Set.projIcc_of_mem _ t.property]
theorem low_unlow {t : I} (h : t ≤ mid) : low (unlow t) = t := by
  change (t : ℝ) ≤ 1 / 2 at h
  have hm : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [t.property.1]
  unfold unlow
  rw [Set.projIcc_of_mem _ hm]
  apply Subtype.ext
  change 2 * (t : ℝ) / 2 = t
  linarith
theorem high_unhigh {t : I} (h : mid ≤ t) : high (unhigh t) = t := by
  change (1:ℝ)/2 ≤ (t : ℝ) at h
  have hm : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [t.property.2]
  unfold unhigh
  rw [Set.projIcc_of_mem _ hm]
  apply Subtype.ext
  change (2 * (t : ℝ) - 1 + 1) / 2 = t
  linarith

theorem low_inj : Function.Injective low := Function.LeftInverse.injective unlow_low
theorem high_inj : Function.Injective high := Function.LeftInverse.injective unhigh_high

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
def timeMap {P : Type*} (f : I → I) (z : P × I) : P × I := (z.1,f z.2)
theorem timeMap_cont {P : Type*} [TopologicalSpace P] {f : I → I} (hf : Continuous f) :
    Continuous (timeMap (P := P) f) := continuous_fst.prodMk (hf.comp continuous_snd)
theorem timeMap_inj {P : Type*} {f : I → I} (hf : Function.Injective f) :
    Function.Injective (timeMap (P := P) f) :=
  fun x y eq => Prod.ext (show (timeMap f x).1 = (timeMap f y).1 from congrArg Prod.fst eq) (hf (congrArg Prod.snd eq))

variable (f g : C(S × I,Y)) (join : ∀ s, f (s,1) = g (s,0))
def paste (join : ∀ s, f (s,1) = g (s,0)) : C(S × I,Y) where
  toFun z := if z.2 ≤ mid then f (timeMap unlow z) else g (timeMap unhigh z)
  continuous_toFun := by
    apply Continuous.if_le (f.continuous.comp (timeMap_cont unlow_cont))
      (g.continuous.comp (timeMap_cont unhigh_cont)) continuous_snd continuous_const
    rintro ⟨x,t⟩ (ht : t = mid)
    subst t
    have hi : unhigh mid = 0 := by rw [show mid = high 0 from join_eq, unhigh_high]
    exact (congrArg (fun t => f (x,t)) (unlow_low 1)).trans
      ((join x).trans (congrArg (fun t => g (x,t)) hi.symm))

theorem paste_low (z : S × I) : paste f g join (timeMap low z) = f z := by
  change (if low z.2 ≤ mid then f (z.1,unlow (low z.2)) else _) = _
  rw [ite_eq_left (low_le _), unlow_low]
theorem paste_high (z : S × I) : paste f g join (timeMap high z) = g z := by
  change (if high z.2 ≤ mid then f (z.1,unlow (high z.2)) else g (z.1,unhigh (high z.2))) = _
  split_ifs with h
  · have e := h.antisymm (high_ge _)
    have hz := high_inj (e.trans join_eq)
    rw [e,show mid = low 1 from rfl,unlow_low,join,← hz]
  · rw [unhigh_high]

variable {F₀ F₁ F₂ : C(S,X)} (A : Track F₀ F₁) (B : Track F₁ F₂)

def rescale {D₀ D₁ : C(S,X)} (T : Track D₀ D₁) (f : I → I) (hf : Continuous f) :
    C(S × I,X × I) := ⟨timeMap f ∘ T.map, (timeMap_cont hf).comp T.map.continuous⟩

theorem match_seam (s : S) : rescale A low low_cont (s,1) = rescale B high high_cont (s,0) := by
  change timeMap low (A.map (s,1)) = timeMap high (B.map (s,0))
  rw [A.top.self_of_nhds s, B.bottom.self_of_nhds s]
  exact Prod.ext rfl join_eq

def concatMap := paste _ _ (match_seam A B)

theorem map_low (z : S × I) : concatMap A B (timeMap low z) = timeMap low (A.map z) :=
  paste_low _ _ (match_seam A B) z
theorem map_high (z : S × I) : concatMap A B (timeMap high z) = timeMap high (B.map z) :=
  paste_high _ _ (match_seam A B) z

theorem track_lt_top {D₀ D₁ : C(S,X)} (T : Track D₀ D₁) (z : S × I) (h : z.2 < 1) :
    (T.map z).2 < 1 := by
  rcases z with ⟨s,t⟩
  by_cases ht : t = 0
  · subst t; rw [T.bottom.self_of_nhds s]; exact zero_lt_one
  exact (T.interior s t (unitInterval.pos_iff_ne_zero.mpr ht) h).2

theorem track_gt_bottom {D₀ D₁ : C(S,X)} (T : Track D₀ D₁) (z : S × I) (h : 0 < z.2) :
    0 < (T.map z).2 := by
  rcases z with ⟨s,t⟩
  by_cases ht : t = 1
  · subst t; rw [T.top.self_of_nhds s]; exact zero_lt_one
  exact (T.interior s t h (lt_of_le_of_ne t.property.2 ht)).1

theorem map_on_low (x : S × I) (h : x.2 ≤ mid) :
    concatMap A B x = timeMap low (A.map (timeMap unlow x)) := by
  rw [← map_low]; exact congrArg _ (Prod.ext rfl (low_unlow h).symm)
theorem map_on_high (x : S × I) (h : mid ≤ x.2) :
    concatMap A B x = timeMap high (B.map (timeMap unhigh x)) := by
  rw [← map_high]; exact congrArg _ (Prod.ext rfl (high_unhigh h).symm)

def concat : Track F₀ F₂ where
  map := concatMap A B
  bottom := by
    have tend : Tendsto unlow (𝓝 0) (𝓝 0) := by
      have h : low 0 = 0 := by apply Subtype.ext; change (0:ℝ) / 2 = 0; norm_num
      have he := unlow_low 0
      rw [h] at he
      simpa only [he] using (unlow_cont.continuousAt (x := 0)).tendsto
    have hmid : (0:I) < mid := by change (0:ℝ) < 1/2; norm_num
    filter_upwards [tend.eventually A.bottom,gt_mem_nhds hmid] with t ht hl
    intro z
    rw [map_on_low _ _ _ (le_of_lt hl)]
    change timeMap low (A.map (z,unlow t)) = _
    rw [ht]; exact Prod.ext rfl (low_unlow hl.le)
  top := by
    have tend : Tendsto unhigh (𝓝 1) (𝓝 1) := by
      have h : high 1 = 1 := by apply Subtype.ext; change ((1:ℝ) + 1) / 2 = 1; norm_num
      have he := unhigh_high 1
      rw [h] at he
      simpa only [he] using (unhigh_cont.continuousAt (x := 1)).tendsto
    have hmid : mid < (1:I) := by change (1:ℝ)/2 < 1; norm_num
    filter_upwards [tend.eventually B.top,lt_mem_nhds hmid] with t ht hl
    intro z
    rw [map_on_high _ _ _ (le_of_lt hl)]
    change timeMap high (B.map (z,unhigh t)) = _
    rw [ht]; exact Prod.ext rfl (high_unhigh hl.le)
  interior := by
    intro s t ht ht'
    rcases le_total t mid with hl | hl
    · rw [map_on_low _ _ _ hl]
      have hpos : 0 < unlow t := unitInterval.pos_iff_ne_zero.mpr (by
        intro eq; have a := low_unlow hl; rw [eq] at a
        have : low 0 = 0 := by apply Subtype.ext; change (0:ℝ) / 2 = 0; norm_num
        exact ht.ne (this.symm.trans a))
      have h := track_gt_bottom A (s,unlow t) hpos
      change 0 < ((A.map (s,unlow t)).2 : ℝ) at h
      change 0 < ((A.map (s,unlow t)).2 : ℝ) / 2 ∧ ((A.map (s,unlow t)).2 : ℝ) / 2 < 1
      constructor <;> linarith [(A.map (s,unlow t)).2.property.2]
    · rw [map_on_high _ _ _ hl]
      have hu : unhigh t < 1 := lt_of_le_of_ne (unhigh t).property.2 (by
        intro eq; have a := high_unhigh hl; rw [eq] at a
        have : high 1 = 1 := by apply Subtype.ext; change ((1:ℝ)+1) / 2 = 1; norm_num
        exact ht'.ne (a.symm.trans this))
      have h := track_lt_top B (s,unhigh t) hu
      change ((B.map (s,unhigh t)).2 : ℝ) < 1 at h
      change 0 < (((B.map (s,unhigh t)).2 : ℝ) + 1) / 2 ∧ (((B.map (s,unhigh t)).2 : ℝ) + 1) / 2 < 1
      constructor <;> linarith [(B.map (s,unhigh t)).2.property.1]

end SurfaceConcordance.Concat
