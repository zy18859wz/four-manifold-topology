module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
variable {M : Type} [TopologicalSpace M]

/-- Contracting the identity to a point annihilates integral H₄. -/
theorem Orientation.no_contraction (o : Orientation M) (m : M)
    (h : (asMap (1 : M ≃ₜ M)).Homotopic (ContinuousMap.const M m)) : False := by
  let a := TopCat.ofHom (ContinuousMap.const M ())
  let b := TopCat.ofHom (ContinuousMap.const Unit m)
  have hz : IsZero (integralH4.obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) 4 (ModuleCat.of.{0} ℤ ℤ) (TopCat.of Unit) (by decide)
  obtain ⟨H⟩ := h
  have he : onH4 (1 : M ≃ₜ M) = integralH4.map (a ≫ b) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom (asMap (1 : M ≃ₜ M))) (g := a ≫ b) H (ModuleCat.of.{0} ℤ ℤ) 4
  rw [onH4_one,integralH4.map_comp,hz.eq_of_src (integralH4.map b) 0,comp_zero] at he
  have hx : o.symm 1 = 0 := congrArg (fun f => f (o.symm 1)) he
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg o hx)

/-- If there were only the identity deck element, the projection would
be a homeomorphism. Interpolation would then contract the base. -/
theorem Deck.moving_of_orientation {G X : Type} [Group G] [MetricSpace X]
    (d : Deck G M X) (o : Orientation M) (I : Interpolation d.ρ) : ∃ g : G, g ≠ 1 := by
  by_contra! hall
  have hinj : Function.Injective d.p := by
    intro x y h
    obtain ⟨g,rfl⟩ := (d.fiber x y).mp h
    rw [hall g,map_one,Homeomorph.one_apply]
  let e := (Equiv.ofBijective d.p ⟨hinj,d.onto⟩).toHomeomorphOfContinuousOpen
    d.continuous_p d.cov.isOpenMap
  let := d.universal
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply o.no_contraction (e x)
  let H : unitInterval × M → M := fun z => e (I.c z.1 (e.symm z.2) x)
  have hc : Continuous H :=
    e.continuous.comp (I.joint.comp (continuous_fst.prodMk
      ((e.symm.continuous.comp continuous_snd).prodMk continuous_const)))
  refine ⟨⟨⟨H,hc⟩,?_,?_⟩⟩
  · intro y
    change e (I.c 0 (e.symm y) x) = y
    rw [I.start,e.apply_symm_apply]
  · intro y
    change e (I.c 1 (e.symm y) x) = e x
    rw [I.finish]

end Niu
