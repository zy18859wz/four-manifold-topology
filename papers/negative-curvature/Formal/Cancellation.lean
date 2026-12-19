module

public import Formal.Mounted
public import Formal.Slab
public import Dilation

@[expose] public section
noncomputable section
namespace Niu

open scoped Classical

/-- A local cancellation on the universal tube with uniform displacement. -/
structure Track (f : ↥Rel) (k : unitInterval → ↥Supported) : Prop where
  start : k 0 = preferredS f
  finish : k 1 = 1
  joint : Continuous (fun z : unitInterval × Strip => (k z.1).val z.2)
  inverse : Continuous (fun z : unitInterval × Strip => (k z.1).val.symm z.2)
  bounded : ∃ D : ℝ, ∀ t z, ‖(k t).val z - z‖ ≤ D

/-- Simultaneous dilation of the real coordinate and the disk coordinates. -/
theorem dilation_track (f : ↥Rel) : ∃ k, Track f k := by
  obtain ⟨D,hD⟩ := Dilation.slab_bound (preferred f) (preferred f).continuous
    (preferred_periodic f) (preferred_exterior f)
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  obtain ⟨hc,hi,hl⟩ := Dilation.isotopy (preferred f) hD
  let r : unitInterval → ℝ := fun t => 1 - t
  have hr (t : unitInterval) : |r t| ≤ 1 := by
    rw [abs_le]
    dsimp [r]
    constructor <;> linarith [t.property.1,t.property.2]
  have ht : Continuous (fun z : unitInterval × Strip => (r z.1, z.2)) := by unfold r; fun_prop
  let K : unitInterval → (Strip ≃ₜ Strip) := fun t =>
    { toFun := Dilation.C (preferred f) (r t)
      invFun := Dilation.C (preferred f).symm (r t)
      left_inv := (hl (r t)).1
      right_inv := (hl (r t)).2
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hi.comp (continuous_const.prodMk continuous_id) }
  have hs (t : unitInterval) : K t ∈ Supported := fun z hz =>
    Dilation.exterior (preferred_exterior f) _ _ ((hr t).trans hz)
  refine ⟨fun t => ⟨K t, hs t⟩, ?_, ?_, hc.comp ht, hi.comp ht, D, ?_⟩
  · apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change Dilation.C (preferred f) (1 - (↑(0:unitInterval):ℝ)) z = preferred f z
    simp
  · apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change Dilation.C (preferred f) (1 - (↑(1:unitInterval):ℝ)) z = z
    simp
  · intro t z
    exact (Dilation.bound hD (r t) z).trans (mul_le_of_le_one_left hd (hr t))

namespace Frame
variable {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X] [ProperSpace X]
  {d : Deck G M X} {g : G} (a : Frame d g) (s : Charts g)
  (f : ↥Rel)

theorem track_joint {k : unitInterval → ↥Supported} (h : Track f k) :
    Continuous (fun z : unitInterval × X => a.mounted s f (k z.1) z.2) ∧
    Continuous (fun z : unitInterval × X => (a.mounted s f (k z.1)).symm z.2) := by
  constructor
  · apply (a.packing s).continuous_paste (fun t => pieces g f (k t))
    intro i
    by_cases hi : i = coreLabel (Subgroup.zpowers g)
    · simp only [pieces,ite_eq_left hi]
      exact (preferred f).continuous.comp continuous_snd
    · simp only [pieces,ite_eq_right hi]
      exact h.joint
  · apply (a.packing s).continuous_paste (fun t i => (pieces g f (k t) i)⁻¹)
    intro i
    by_cases hi : i = coreLabel (Subgroup.zpowers g)
    · simp only [pieces,ite_eq_left hi]
      exact (preferred f).symm.continuous.comp continuous_snd
    · simp only [pieces,ite_eq_right hi]
      exact h.inverse

/-- Translating the evaluated pair puts both points in one compact slab.
The resulting constant is independent of both label and chart choice. -/
theorem track_bound (hi : ∀ x, Isometry (d.ρ x))
    {k : unitInterval → ↥Supported} (h : Track f k) :
    ∃ C : ℝ, ∀ (s : Charts g) (t : unitInterval) (x : X), dist x (a.mounted s f (k t) x) ≤ C := by
  obtain ⟨D,hD⟩ := h.bounded
  obtain ⟨C,hC,hslab⟩ := a.slab hi D
  refine ⟨C,?_⟩
  intro s t x
  by_cases hx : d.p x ∈ Set.range a.embed
  · obtain ⟨i,w,hw⟩ := (a.member s x).mp hx
    change a.chart (s.rep i) (inc w) = x at hw
    have hz : ‖(inc w).2‖ ≤ 1 := disk_le _
    rw [← hw, a.mounted_at s f _ i (inc w) hz]
    apply hslab _ _ _ hz (keeps_disk _ _ hz)
    unfold pieces
    split
    · rw [← h.start]
      exact hD 0 _
    · exact hD t _
  · rw [a.mounted_off s f _ x hx,dist_self]
    exact hC

/-- Full topological cancellation, applicable to every boundary-fixing
homeomorphism. The first map is the canonical implant lift. -/
theorem cancel (hi : ∀ x, Isometry (d.ρ x)) :
    ∃ F : unitInterval → X ≃ₜ X,
      F 0 = a.mounted s f (preferredS f) ∧
      (∀ z, F 1 (a.τ z) = a.τ (preferred f z)) ∧
      (∀ t, Commute (F t) (d.ρ g)) ∧
      Continuous (fun p : unitInterval × X => F p.1 p.2) ∧
      Continuous (fun p : unitInterval × X => (F p.1).symm p.2) ∧
      ∃ C : ℝ, ∀ t x, dist x (F t x) ≤ C := by
  obtain ⟨k,h⟩ := dilation_track f
  obtain ⟨hc,hj⟩ := a.track_joint s f h
  obtain ⟨C,hC⟩ := a.track_bound f hi h
  exact ⟨fun t => a.mounted s f (k t), congrArg (a.mounted s f) h.start,
    by dsimp only; rw [h.finish]; exact a.terminal s f,
    fun _ => a.mounted_commutes s f _, hc,hj,C,hC s⟩

end Frame
end Niu
