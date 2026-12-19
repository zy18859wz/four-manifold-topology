module

public import Formal.Bounds
public import Formal.Implant

@[expose] public section
noncomputable section
namespace Niu

open Topology
variable {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X]

/-- The topology of a framed tube at the chosen scale. -/
structure Frame (d : Deck G M X) (g : G) where
  τ : Strip ≃ₜ X
  periodic : ∀ (n : ℤ) (z : Strip), τ (z.1 + n,z.2) = d.ρ (g^n) (τ z)
  small : ∀ w w' : W, d.p (τ (inc w)) = d.p (τ (inc w')) → proj w = proj w'

namespace Frame
variable {d : Deck G M X} {g : G} (a : Frame d g)

def chart (x : G) : Strip ≃ₜ X := a.τ.trans (d.ρ x)
def tube (x : G) : Set X := Set.range (fun w : W => a.chart x (inc w))
def embed (v : V) : M := d.p (a.τ (inc (proj_surjective v).choose))

theorem chart_apply (x : G) (z : Strip) : a.chart x z = d.ρ x (a.τ z) := rfl

theorem embed_proj (w : W) : a.embed (proj w) = d.p (a.τ (inc w)) := by
  obtain ⟨n,hn⟩ := (proj_eq_iff _ _).mp (proj_surjective (proj w)).choose_spec
  rw [embed, hn]
  change d.p (a.τ ((inc w).1+n,(inc w).2)) = _
  rw [a.periodic, d.project]

theorem chart_proj (x : G) (w : W) :
    d.p (a.chart x (inc w)) = a.embed (proj w) := by
  rw [chart_apply, d.project, embed_proj]

theorem embed_inj : Function.Injective a.embed := by
  intro v v' h
  obtain ⟨w,rfl⟩ := proj_surjective v
  obtain ⟨w',rfl⟩ := proj_surjective v'
  rw [a.embed_proj,a.embed_proj] at h
  exact a.small w w' h

theorem embed_cont : Continuous a.embed := by
  apply isQuotientMap_proj.continuous_iff.mpr
  have e : a.embed ∘ proj = d.p ∘ a.τ ∘ inc := funext a.embed_proj
  rw [e]
  exact d.continuous_p.comp (a.τ.continuous.comp continuous_inc)

theorem patch [T2Space M] : Patch a.embed := by
  refine ⟨(a.embed_cont.isClosedEmbedding a.embed_inj).isEmbedding, ?_⟩
  let U := {z : Strip | ‖z.2‖ < 1}
  have hopen : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have eq : a.embed '' {v : V | ‖v.2.val‖ < 1} = (d.p ∘ a.τ) '' U := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨w,rfl⟩ := proj_surjective v
      exact ⟨inc w, hv, (a.embed_proj w).symm⟩
    · rintro ⟨z,hz,rfl⟩
      let w : W := (z.1,⟨z.2, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt hz⟩)
      exact ⟨proj w,hz,a.embed_proj w⟩
  rw [eq]
  exact (d.cov.isOpenMap.comp a.τ.isOpenMap) _ hopen

theorem chart_mul (x y : G) (z : Strip) :
    a.chart (x*y) z = d.ρ x (a.chart y z) := by
  rw [chart_apply, map_mul, Homeomorph.mul_apply, chart_apply]

@[simp] theorem chart_one (z : Strip) : a.chart 1 z = a.τ z := by
  rw [chart_apply,map_one,Homeomorph.one_apply]

theorem change_chart (x : G) (n : ℤ) (z : Strip) :
    a.chart (x * g^n) z = a.chart x (z.1+n,z.2) := by
  rw [chart_apply, map_mul, Homeomorph.mul_apply, chart_apply, a.periodic]

theorem meet_strong (x y : G) (w w' : W)
    (e : a.chart x (inc w) = a.chart y (inc w')) :
    ∃ n : ℤ, w = (w'.1+n,w'.2) ∧ y = x * g^n := by
  have eq := congrArg d.p e
  rw [chart_proj,chart_proj] at eq
  obtain ⟨n,hn⟩ := (proj_eq_iff w w').mp (a.embed_inj eq)
  refine ⟨n,hn,?_⟩
  apply d.orbit_inj (a.τ (inc w'))
  change a.chart y (inc w') = a.chart (x * g^n) (inc w')
  rw [← e, hn, a.change_chart]
  rfl

theorem meet (x y : G) (w w' : W) (e : a.chart x (inc w) = a.chart y (inc w')) :
    (x : G ⧸ Subgroup.zpowers g) = (y : G ⧸ Subgroup.zpowers g) := by
  obtain ⟨n,_,rfl⟩ := a.meet_strong x y w w' e
  exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩)

theorem tube_subset (x y : G) (e : (x : G ⧸ Subgroup.zpowers g) = (y : G ⧸ Subgroup.zpowers g)) :
    a.tube y ⊆ a.tube x := by
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp e)
  have hy : y = x * g^n := by rw [hn, mul_inv_cancel_left]
  rintro _ ⟨w,rfl⟩
  exact ⟨(w.1+n,w.2),by dsimp only; rw [hy,a.change_chart]; rfl⟩

theorem tube_eq (x y : G) (e : (x : G ⧸ Subgroup.zpowers g) = (y : G ⧸ Subgroup.zpowers g)) :
    a.tube x = a.tube y := Set.Subset.antisymm (a.tube_subset y x e.symm) (a.tube_subset x y e)

theorem closed_inc : IsClosedEmbedding inc :=
  IsClosedEmbedding.id.prodMap (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)

theorem finite_labels (K : Set X) (h : IsCompact K) :
    {i : G ⧸ Subgroup.zpowers g | ∃ x : G, (x : G ⧸ Subgroup.zpowers g) = i ∧
      (a.tube x ∩ K).Nonempty}.Finite := by
  let C := Set.Icc (0:ℝ) 1 ×ˢ (Set.univ : Set Disk)
  have hc : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hf := d.proper _ K (hc.image (a.τ.continuous.comp continuous_inc)) h
  refine (hf.image (fun x : G => (x : G ⧸ Subgroup.zpowers g))).subset ?_
  rintro _ ⟨x,rfl,y,⟨w,rfl⟩,hy⟩
  let n := ⌊w.1⌋
  let w₀ : W := (Int.fract w.1,w.2)
  have hw : w₀ ∈ C := ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,Set.mem_univ _⟩
  refine ⟨x*g^n, ⟨_, ⟨w₀,hw,rfl⟩, ?_⟩, ?_⟩
  · change a.chart (x*g^n) (inc w₀) ∈ K
    rw [a.change_chart]
    have eq : ((inc w₀).1+n,(inc w₀).2) = inc w := by
      refine Prod.ext ?_ rfl
      exact sub_add_cancel w.1 (n:ℝ)
    rwa [eq]
  · exact (QuotientGroup.eq.mpr (by
      rw [inv_mul_cancel_left]
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩)).symm

include a in
theorem proper_cyclic (hk : CocompactDeck d.ρ) : Subgroup.zpowers g ≠ ⊤ := by
  intro h
  obtain ⟨K,hK,hc⟩ := hk
  obtain ⟨D,hD⟩ := hK.bddAbove_image (continuous_snd.comp a.τ.symm.continuous).norm.continuousOn
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ Euc3 D
  obtain ⟨x,y,hy,he⟩ := hc (a.τ (0,v))
  have hx : x ∈ Subgroup.zpowers g := h.symm ▸ (show x ∈ (⊤ : Subgroup G) from trivial)
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have ee : (a.τ.symm y).2 = v := by
    have e : ((a.τ.symm y).1+n,(a.τ.symm y).2) = ((0:ℝ),v) := by
      apply a.τ.injective
      rw [a.periodic, a.τ.apply_symm_apply, he]
    exact congrArg Prod.snd e
  exact (not_le_of_gt hv) (hD ⟨y,hy,congrArg norm ee⟩)

include a in
theorem center (hk : CocompactDeck d.ρ) (hu : UniqueAxes d.ρ)
    (hi : ∀ x, Isometry (d.ρ x)) {c : ℝ → X} {L : ℝ} (ax : ShortestAxis d.ρ g c L) :
    Subgroup.center G = ⊥ :=
  center_eq_bot _ (ax.malnormal hu hi) (Subgroup.zpowers_ne_bot.mpr ax.ne_one) (a.proper_cyclic hk)

end Frame
end Niu
