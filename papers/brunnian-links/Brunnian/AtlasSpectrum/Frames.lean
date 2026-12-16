module

public import Brunnian.AtlasSpectrum.Surgery
public import Brunnian.Background.Orientation

/-!
# Orientation in an arbitrary atlas

A field of volume forms evaluates four velocities of curves through a
point. Its value is represented in each chart by a continuous family
of alternating forms. Only derivatives of curves in the manifold
enter the definition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Filter Topology

variable {E : Type} [TopologicalSpace E]

namespace Atlas
abbrev Volume := AlternatingMap ℝ V ℝ (Fin 4)

/-- Four curves continuous at their common center. -/
def Through (x : E) (γ : Fin 4 → ℝ → E) : Prop :=
  ∀ j, γ j 0 = x ∧ ContinuousAt (γ j) 0

def Derivatives (a : E → V) (γ : Fin 4 → ℝ → E) (v : Fin 4 → V) : Prop :=
  ∀ j, HasDerivAt (a ∘ γ j) (v j) 0

structure Orientation (A : Atlas 4 E) where
  value : E → (Fin 4 → ℝ → E) → ℝ
  chart : ∀ i, ∃ ω : E → Volume,
    (∀ v, ContinuousOn (fun x => ω x v) (A.interior ∩ (A.chart i).source)) ∧
    ∀ x ∈ A.interior ∩ (A.chart i).source, ∀ γ, Through x γ →
      ∀ v, Derivatives (A.coord i) γ v → value x γ = ω x v
  nonzero : ∀ x ∈ A.interior, ∃ γ, Through x γ ∧
    (∃ v, Derivatives (A.coord x) γ v) ∧ value x γ ≠ 0

def Orientable (A : Atlas 4 E) : Prop := Nonempty A.Orientation

/-- Continuous linear representatives of a coordinate change, tested on curves. -/
def FrameChange (a b : E → V) (U : Set E) : Prop :=
  ∃ L : E → V →L[ℝ] V, ContinuousOn L U ∧
    ∀ x ∈ U, ∀ γ, Through x γ → ∀ v, Derivatives a γ v →
      Derivatives b γ (fun j => L x (v j))

theorem FrameChange.of_smooth {U : Set E} {a b : E → V} {u : V → V}
    (hU : IsOpen U) (ha : ContinuousOn a U) (hu : SmoothOn u (a '' U))
    (he : ∀ x ∈ U, u (a x) = b x) : FrameChange a b U := by
  obtain ⟨L,hL,d⟩ := hu.differential
  refine ⟨L ∘ a,hL.comp ha (mapsTo_image _ _),?_⟩
  intro x hx γ hγ v hv j
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), γ j t ∈ U :=
    (hγ j).2.preimage_mem_nhds (hU.mem_nhds ((hγ j).1.symm ▸ hx))
  have k := d _ (mem_image_of_mem a hx) (a ∘ γ j) (congrArg a (hγ j).1)
    (hv j) (hm.mono fun _ h => mem_image_of_mem _ h)
  exact k.congr_of_eventuallyEq (hm.mono fun _ h => (he _ h).symm)

/-- A continuous family can also be evaluated on continuously varying vectors. -/
theorem volume_eval {U : Set E} {ω : E → Volume}
    (h : ∀ v, ContinuousOn (fun x => ω x v) U)
    (g : Fin 4 → E → V) (hg : ∀ i, ContinuousOn (g i) U) :
    ContinuousOn (fun x => ω x (fun i => g i x)) U := by
  simp_rw [form_expansion (ω _) (fun i => g i _)]
  refine continuousOn_finsetSum _ fun r _ => ?_
  have hx : ContinuousOn (fun x => ∏ i, g i x (r i)) U :=
    continuousOn_finsetProd _ fun i _ => (continuous_apply (r i)).comp_continuousOn (hg i)
  exact hx.smul (h (fun i => Pi.basisFun ℝ _ (r i)))

end Atlas

namespace Realization
open Atlas
variable {A : Atlas 4 E} (P : Realization A)

theorem frame_coord (i : E) :
    FrameChange P.point (A.coord i) (A.chart i).source := by
  obtain ⟨u,hu,he⟩ := P.coordinates i
  exact .of_smooth (A.chart i).open_source P.embedding.continuous.continuousOn hu.smooth he

theorem coord_frame (i : E) :
    FrameChange (A.coord i) P.point (A.chart i).source := by
  obtain ⟨u,hu,he⟩ := P.coordinates i
  obtain ⟨v,hv,hl,_⟩ := hu.inverse_exists
  have hc : ContinuousOn (A.coord i) (A.chart i).source :=
    continuous_subtype_val.comp_continuousOn (A.chart i).continuousOn
  apply FrameChange.of_smooth (u := v) (A.chart i).open_source hc (hv.smooth.mono ?_)
  · intro x hx
    rw [← he x hx]
    exact hl (mem_image_of_mem _ hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨A.chart i x,(A.chart i).map_source hx,rfl⟩

theorem velocity_iff (x : E) (v : Fin 4 → V) :
    (∀ j, Velocity P.body.pts (P.point x) (v j)) ↔
      ∃ γ, Through x γ ∧ Derivatives P.point γ v := by
  constructor
  · intro h
    choose γ he hd hm using h
    have k (j : Fin 4) : HasDerivAt (P.point ∘ P.decode ∘ γ j) (v j) 0 :=
      (hd j).congr_of_eventuallyEq ((hm j).mono fun _ ht => P.point_decode ht)
    refine ⟨fun j => P.decode ∘ γ j,fun j => ⟨?_,?_⟩,k⟩
    · exact (congrArg P.decode (he j)).trans (P.decode_point x)
    · exact P.embedding.isInducing.continuousAt_iff.mpr (k j).continuousAt
  · rintro ⟨γ,hγ,hd⟩ j
    exact ⟨P.point ∘ γ j,congrArg P.point (hγ j).1,hd j,Eventually.of_forall fun _ => P.mem _⟩

end Realization
end Brunnian.Classifying
