module

public import Brunnian.Atlas.MotionModels

/-!
# Realizing a prescribed diffeomorphism

An identification with an embedded manifold in the atlas sense
already gives a realization. A change of the target embedding can
prescribe the new position of every point.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function

variable {n : ℕ} {E : Type} [TopologicalSpace E]
    {A : Atlas n E} {D : Body n} {f : D.pts → E}

/-- Reconstruct the coordinate compatibility of a realization from a
chartwise diffeomorphism whose domain has the native atlas. -/
def ofNativeDiff (h : (Atlas.native D).Diffeomorphism A f univ univ) : Realization A where
  body := D
  identify := h.homeo
  compat i := by
    obtain ⟨u,hu,eu⟩ := h.smooth.2 D.base i
    obtain ⟨g,hg,hgs⟩ := h.inverse
    obtain ⟨v,hv,ev⟩ := hgs.2 i D.base
    have e (x : D.pts) (hx : f x ∈ (A.chart i).source) :
        u x = A.coord i (f x) := eu x ⟨⟨trivial,trivial⟩,hx⟩
    have k (x : D.pts) (hx : f x ∈ (A.chart i).source) :
        f x ∈ A.overlap (Atlas.native D) g (f '' univ) i D.base :=
      ⟨⟨mem_image_of_mem _ (mem_univ x),hx⟩,trivial⟩
    refine ⟨u,⟨⟨?_,hu.mono ?_,v,?_,hv.mono ?_⟩,?_⟩,e⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [e x hx]
      exact ⟨A.chart i (f x),(A.chart i).mapsTo hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,⟨⟨trivial,trivial⟩,hx⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [e x hx,ev _ (k x hx),hg (mem_univ x)]
      rfl
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [e x hx]
      exact mem_image_of_mem _ (k x hx)
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,_,hx⟩ := h.onto (mem_univ ((A.chart i).symm y))
      have hxi : f x ∈ (A.chart i).source := hx.symm ▸ (A.chart i).map_target hy
      refine ⟨x,mem_image_of_mem _ (show x ∈ h.homeo ⁻¹' (A.chart i).source from hxi),?_⟩
      rw [e x hxi,hx,Atlas.coord,(A.chart i).right_inv hy]

theorem ofNativeDiff_apply (h : (Atlas.native D).Diffeomorphism A f univ univ)
    (x : D.pts) : (ofNativeDiff h).point (f x) = x.val :=
  congrArg Subtype.val (h.homeo.symm_apply_apply x)

variable (P : Realization A)

theorem identify_diff :
    (Atlas.native P.body).Diffeomorphism A P.identify univ univ := by
  have eq (x : P.body.pts) : id ((native P.body).point x) = P.point (P.identify x) :=
    congrArg Subtype.val (P.identify.symm_apply_apply x).symm
  exact ((native P.body).full_diff_iff P eq).mpr (.id _)

/-- Every specified change of embedding can be made a realization. -/
theorem reembed (D : Body n) {a : V → V} (ha : IsDiff a P.body.pts D.pts) :
    ∃ Q : Realization A, Q.body = D ∧ ∀ x, Q.point x = a (P.point x) := by
  obtain ⟨b,hb,_,hr⟩ := ha.inverse_exists
  obtain ⟨f,hf⟩ := (native D).recover_map P (a := b) hb.maps
  have h := ((native D).full_diff_iff P hf).mpr hb
  refine ⟨ofNativeDiff h,rfl,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := surjOn_univ.mp h.onto x
  rw [ofNativeDiff_apply,← hf,hr ((native D).mem y)]
  rfl

end Brunnian.Classifying.Realization
