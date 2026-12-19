module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

open Topology

variable {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X]

/-- The product of this quotient with any parameter space is a quotient. -/
theorem quotient_prod {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {p : A → B} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    IsQuotientMap (Prod.map (id : Y → Y) p) :=
  (IsOpenMap.id.prodMap hp.isOpenMap).isQuotientMap
    (continuous_id.prodMap hp.continuous) (Function.surjective_id.prodMap hs)

namespace Deck
variable (d : Deck G M X)

/-- Equivariant geodesic interpolation, descended through the cover. -/
theorem homotopy (I : Interpolation d.ρ) {f : M ≃ₜ M} {F : X ≃ₜ X}
    (hp : d.Over f F) (he : d.Central F) : (asMap 1).Homotopic (asMap f) := by
  obtain ⟨s,hs⟩ := d.onto.hasRightInverse
  let H : unitInterval × M → M := fun z => d.p (I.c z.1 (s z.2) (F (s z.2)))
  have hc : Continuous H := by
    apply (quotient_prod d.cov d.onto).continuous_iff.mpr
    have eq : H ∘ (Prod.map id d.p) =
        fun z : unitInterval × X => d.p (I.c z.1 z.2 (F z.2)) := by
      funext z
      obtain ⟨a,ha⟩ := (d.fiber z.2 (s (d.p z.2))).mp (hs _).symm
      change d.p (I.c z.1 (s (d.p z.2)) (F (s (d.p z.2)))) = _
      rw [← ha, (d.central_iff F).mp he, I.equiv, d.project]
    rw [eq]
    exact d.continuous_p.comp (I.joint.comp (continuous_fst.prodMk
      (continuous_snd.prodMk (F.continuous.comp continuous_snd))))
  refine ⟨⟨⟨H, hc⟩, ?_, ?_⟩⟩
  · intro x
    change d.p (I.c 0 (s x) (F (s x))) = x
    rw [I.start, hs x]
  · intro x
    change d.p (I.c 1 (s x) (F (s x))) = f x
    rw [I.finish, hp, hs x]

theorem homotopy_iff (I : Interpolation d.ρ) (f : M ≃ₜ M) :
    d.outer f = 1 ↔ (asMap 1).Homotopic (asMap f) := by
  refine ⟨?_, d.outer_null⟩
  intro h
  obtain ⟨_, hp, hc⟩ := (d.ker_iff f).mp h
  exact d.homotopy I hp hc

theorem uniform {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (hi : ∀ a, Isometry (d.ρ a)) (hk : CocompactDeck d.ρ)
    (F : Y → (X ≃ₜ X)) (he : ∀ y, d.Central (F y))
    (hc : Continuous (fun z : Y × X => F z.1 z.2)) :
    ∃ D : ℝ, ∀ t x, dist x (F t x) ≤ D := by
  obtain ⟨K, hK, cover⟩ := hk
  obtain ⟨D,hD⟩ := (isCompact_univ.prod hK).bddAbove_image
    (continuous_snd.dist hc).continuousOn
  refine ⟨D, fun t y => ?_⟩
  obtain ⟨a,x,hx,rfl⟩ := cover y
  rw [(d.central_iff _).mp (he t), (hi a).dist_eq]
  exact hD ⟨(t,x), ⟨Set.mem_univ _,hx⟩, rfl⟩

theorem bounded (hi : ∀ a, Isometry (d.ρ a)) (hk : CocompactDeck d.ρ)
    {F : X ≃ₜ X} (he : d.Central F) : ∃ D : ℝ, ∀ x, dist x (F x) ≤ D := by
  obtain ⟨D,hD⟩ := d.uniform hi hk (fun _ : Unit => F) (fun _ => he)
    (F.continuous.comp continuous_snd)
  exact ⟨D,hD ()⟩

end Deck
end Niu
