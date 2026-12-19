module

public import Formal.Paste
public import Formal.LocalTop

@[expose] public section
noncomputable section
namespace Niu

open Topology
open scoped Classical
variable {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X]

abbrev Labels (g : G) := G ⧸ Subgroup.zpowers g
abbrev Charts (g : G) := ChartChoice (Subgroup.zpowers g)

def diskPoint (z : Strip) (hz : ‖z.2‖ ≤ 1) : W :=
  (z.1,⟨z.2,by rwa [Metric.mem_closedBall,dist_zero_right]⟩)

def preferredS : ↥Rel →* ↥Supported :=
  preferred.codRestrict Supported (fun f => preferred_exterior f)

def pieces (g : G) (f : ↥Rel) (k : ↥Supported) (i : Labels g) : ↥Supported :=
  if i = coreLabel (Subgroup.zpowers g) then preferredS f else k

namespace Frame
variable {d : Deck G M X} {g : G} (a : Frame d g) (s : Charts g)
local notation "H" => (Subgroup.zpowers g)
local notation "o₀" => (coreLabel H)

variable [ProperSpace X]

/-- Every chart in a free H-orbit is propagated from its selected lift. -/
def packing : Packing (Labels g) X where
  φ i := a.chart (s.rep i)
  separate i j z w hz hw he :=
    (s.reps i).symm.trans ((a.meet _ _ (diskPoint z hz) (diskPoint w hw) he).trans (s.reps j))
  finite x := by
    let K := Metric.closedBall x 1
    refine ⟨K,Metric.closedBall_mem_nhds x zero_lt_one,
      (a.finite_labels K (isCompact_closedBall _ _)).subset ?_⟩
    intro i hi
    exact ⟨s.rep i, s.reps i, hi⟩

theorem member (x : X) :
    d.p x ∈ Set.range a.embed ↔ ∃ i, x ∈ (a.packing s).cell i := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := proj_surjective v
    rw [a.embed_proj] at hv
    obtain ⟨u,hu⟩ := (d.fiber _ _).mp hv
    let i : Labels g := u
    refine ⟨i,?_⟩
    change x ∈ a.tube (s.rep i)
    rw [a.tube_eq _ u (s.reps i)]
    exact ⟨w,hu⟩
  · rintro ⟨i,w,rfl⟩
    exact ⟨proj w,(a.chart_proj (s.rep i) w).symm⟩

/-- One fixed homeomorphism per noncore tube. No periodicity of k is imposed. -/
def mounted (f : ↥Rel) (k : ↥Supported) : X ≃ₜ X :=
  (a.packing s).glue (pieces g f k)

theorem mounted_at (f : ↥Rel) (k : ↥Supported) (i : Labels g) (z : Strip)
    (hz : ‖z.2‖ ≤ 1) :
    a.mounted s f k (a.chart (s.rep i) z) = a.chart (s.rep i) ((pieces g f k i).val z) :=
  (a.packing s).paste_at _ _ _ hz

theorem mounted_off (f : ↥Rel) (k : ↥Supported) (x : X) (h : d.p x ∉ Set.range a.embed) :
    a.mounted s f k x = x :=
  (a.packing s).paste_out _ (mt (a.member s x).mpr h)

theorem on_core (f : ↥Rel) (k : ↥Supported) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    a.mounted s f k (a.τ z) = a.τ (preferred f z) := by
  have h := a.mounted_at s f k o₀ z hz
  rw [s.core, a.chart_one, a.chart_one, pieces, ite_eq_left rfl] at h
  exact h

theorem on_other (f : ↥Rel) (k : ↥Supported) (i : Labels g) (hi : i ≠ o₀)
    (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    a.mounted s f k (a.chart (s.rep i) z) = a.chart (s.rep i) (k.val z) := by
  rw [a.mounted_at s f k i z hz,pieces,ite_eq_right hi]

/-- The corrected equivariance. No commutation with the unit shift on a
noncore chart is used. -/
theorem mounted_commutes (f : ↥Rel) (k : ↥Supported) :
    Commute (a.mounted s f k) (d.ρ g) := by
  apply Homeomorph.ext
  intro x
  change a.mounted s f k (d.ρ g x) = d.ρ g (a.mounted s f k x)
  by_cases hx : d.p x ∈ Set.range a.embed
  · obtain ⟨i,w,hw⟩ := (a.member s x).mp hx
    change a.chart (s.rep i) (inc w) = x at hw
    rw [← hw]
    have hz : ‖(inc w).2‖ ≤ 1 := disk_le _
    by_cases hi : i = o₀
    · rw [hi,s.core,a.chart_one,a.on_core s f k _ hz]
      have shift (z : Strip) : d.ρ g (a.τ z) = a.τ (z.1+(1:ℤ),z.2) := by
        rw [a.periodic,zpow_one]
      rw [shift, shift, a.on_core s f k ((inc w).1+(1:ℤ),(inc w).2) hz, preferred_periodic]
      exact congrArg a.τ (Prod.ext rfl (add_zero _))
    · have hh : g ∈ H := Subgroup.mem_zpowers _
      have hn := ChartChoice.noncore_translate H hh hi (s.reps i)
      have he := a.on_other s f k _ hn (inc w) hz
      rw [s.move i hi g hh, a.chart_mul, a.chart_mul] at he
      rw [a.on_other s f k i hi _ hz]
      exact he
  · rw [a.mounted_off s f k x hx, a.mounted_off s f k _ (by rw [d.project]; exact hx)]

theorem terminal (f : ↥Rel) (z : Strip) :
    a.mounted s f 1 (a.τ z) = a.τ (preferred f z) := by
  by_cases hz : ‖z.2‖ ≤ 1
  · exact a.on_core s f 1 z hz
  rw [preferred_exterior f z (le_of_not_ge hz)]
  by_cases h : d.p (a.τ z) ∈ Set.range a.embed
  · obtain ⟨i,w,hw⟩ := (a.member s _).mp h
    change a.chart (s.rep i) (inc w) = a.τ z at hw
    have hi : i ≠ o₀ := by
      intro e
      rw [e,s.core,a.chart_one] at hw
      apply hz
      rw [← a.τ.injective hw]
      exact disk_le _
    rw [← hw, a.on_other s f 1 i hi (inc w) (disk_le w.2)]
    rfl
  · exact a.mounted_off s f 1 _ h

/-- At the initial time the preferred lift is identical in *every*
covering parametrization. -/
theorem initial (f : ↥Rel) (x : G) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    a.mounted s f (preferredS f) (a.chart x z) = a.chart x (preferred f z) := by
  let i : Labels g := x
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp (s.reps i))
  have hx : x = s.rep i * g^n := by rw [hn, mul_inv_cancel_left]
  rw [hx,a.change_chart,a.change_chart,a.mounted_at s f (preferredS f) i (z.1+n,z.2) hz]
  have eq : pieces g f (preferredS f) i = preferredS f := by simp [pieces]
  rw [eq]
  change a.chart (s.rep i) (preferred f (z.1+n,z.2)) = _
  rw [preferred_periodic]
  exact congrArg (a.chart (s.rep i)) (Prod.ext rfl (add_zero _))

theorem initial_central (f : ↥Rel) : d.Central (a.mounted s f (preferredS f)) := by
  apply (d.central_iff _).mpr
  intro h x
  by_cases hx : d.p x ∈ Set.range a.embed
  · obtain ⟨i,w,hw⟩ := (a.member s x).mp hx
    change a.chart (s.rep i) (inc w) = x at hw
    have hz : ‖(inc w).2‖ ≤ 1 := disk_le _
    rw [← hw, ← a.chart_mul, a.initial s f _ _ hz, a.initial s f _ _ hz,a.chart_mul]
  · rw [a.mounted_off s f _ x hx, a.mounted_off s f _ _ (by rw [d.project]; exact hx)]

theorem initial_over [T2Space M] (f : ↥Rel) :
    d.Over (a.patch.implant f) (a.mounted s f (preferredS f)) := by
  intro x
  by_cases hx : d.p x ∈ Set.range a.embed
  · obtain ⟨i,w,hw⟩ := (a.member s x).mp hx
    change a.chart (s.rep i) (inc w) = x at hw
    rw [← hw, a.initial s f _ (inc w) (disk_le w.2), preferred_inc, a.chart_proj, a.chart_proj,
      a.patch.implant_on, proj_liftW]
  · rw [a.mounted_off s f _ x hx, a.patch.implant_off f hx]

end Frame
end Niu
