module

public import Formal.Deck

@[expose] public section
noncomputable section
namespace Niu

namespace Deck
variable {G M X : Type} [Group G] [TopologicalSpace M] [TopologicalSpace X]
  (d : Deck G M X)

/-- A continuous lift of a homeomorphism is itself a homeomorphism. -/
theorem realize {f : M ≃ₜ M} {u : X → X} (hu : Continuous u)
    (h : ∀ x, d.p (u x) = f (d.p x)) :
    ∃ F : X ≃ₜ X, d.Over f F ∧ ∀ x, F x = u x := by
  let := d.universal
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, hF⟩ := d.lift_exists f
  obtain ⟨a, ha⟩ := (d.fiber (F x) (u x)).mp ((hF x).trans (h x).symm)
  have hp : d.Over f (d.ρ a * F) := by
    simpa only [one_mul] using (d.deck_over a).mul hF
  refine ⟨_, hp, congrFun (d.cov.eq_of_comp_eq (d.ρ a * F).continuous hu ?_ x ha)⟩
  exact funext fun y => (hp y).trans (h y).symm

/-- A lift starting centrally over the identity stays central. The argument
also applies when the maps in the middle are not homeomorphisms. -/
theorem lift_track (H : C(unitInterval × M, M)) (F : X ≃ₜ X)
    (h : ∀ x, H (0, d.p x) = d.p (F x)) (hc : d.Central F) :
    ∃ K : C(unitInterval × X, X), (∀ t x, d.p (K (t,x)) = H (t, d.p x)) ∧
      (∀ t a x, K (t, d.ρ a x) = d.ρ a (K (t,x))) ∧ (∀ x, K (0,x) = F x) := by
  let H' : C(unitInterval × X, M) :=
    ⟨fun z => H (z.1, d.p z.2), H.continuous.comp (continuous_id.prodMap d.continuous_p)⟩
  let K := d.cov.liftHomotopy H' (asMap F) h
  have hK : ∀ t x, d.p (K (t,x)) = H (t, d.p x) := fun t x =>
    congrFun (d.cov.liftHomotopy_lifts H' (asMap F) h) (t,x)
  have h0 : ∀ x, K (0,x) = F x := d.cov.liftHomotopy_zero H' (asMap F) h
  refine ⟨K, hK, ?_, h0⟩
  intro t a x
  apply lift_commutes d.cov (d.ρ a) (d.project a) K _ _ t x
  · intro s y
    rw [hK, hK, d.project]
  · intro y
    rw [h0, h0, (d.central_iff F).mp hc]

theorem outer_null {f : M ≃ₜ M} (h : (asMap 1).Homotopic (asMap f)) :
    d.outer f = 1 := by
  obtain ⟨H⟩ := h
  obtain ⟨K, hk, he, _⟩ := d.lift_track H.toContinuousMap 1
    (fun x => H.map_zero_left _) (fun a => by rw [one_mul, mul_one])
  obtain ⟨u, hu, eu⟩ := d.realize (f := f) (u := fun x => K (1,x))
    (K.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x => (hk 1 x).trans (H.map_one_left _))
  refine (d.ker_iff f).mpr ⟨u, hu, (d.central_iff u).mpr ?_⟩
  intro a x
  rw [eu, eu]
  exact he 1 a x

theorem canonical_joint (hz : Subgroup.center G = ⊥) (f : unitInterval → ↥d.outer.ker)
    (hc : Continuous (fun z : unitInterval × M => (f z.1).val z.2)) :
    Continuous (fun z : unitInterval × X => d.canonical hz (f z.1) z.2) := by
  let H : C(unitInterval × M, M) := ⟨_, hc⟩
  obtain ⟨K, hk, he, _⟩ := d.lift_track H (d.canonical hz (f 0))
    (fun x => (d.canonical_over hz (f 0) x).symm) (d.canonical_central hz _)
  refine K.continuous.congr ?_
  rintro ⟨t,x⟩
  obtain ⟨u, hu, eu⟩ := d.realize (f := (f t).val) (u := fun x => K (t,x))
    (K.continuous.comp (continuous_const.prodMk continuous_id)) (hk t)
  have hcu : d.Central u := by
    apply (d.central_iff u).mpr
    intro a y
    rw [eu, eu]
    exact he t a y
  exact (eu x).symm.trans (DFunLike.congr_fun
    (d.central_unique hz hu hcu (d.canonical_over hz _) (d.canonical_central hz _)) x)

end Deck
end Niu
