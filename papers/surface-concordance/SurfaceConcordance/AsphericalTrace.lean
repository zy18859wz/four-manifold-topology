import SurfaceConcordance.MarkedExistence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Evaluation of genuine loops of continuous maps in the compact-open topology.
Naturality forces the trace into the centralizer. A surjective induced map makes
it central, and an isomorphism detects it in the center of the source group. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]

def evaluateAt (v : S) (E : Type*) [TopologicalSpace E] : C(C(S,E),E) :=
  ⟨fun h => h v,continuous_eval_const v⟩

def traceClass {F : C(S,E)} (v : S) (γ : Path F F) : FundamentalGroup E (F v) :=
  FundamentalGroup.map (evaluateAt v E) F (FundamentalGroup.fromPath ⟦γ⟧)

theorem trace_project (p : C(E,X)) {F : C(S,E)} (v : S) (γ : Path F F) :
    traceClass v (γ.map (ContinuousMap.continuous_postcomp p)) =
      FundamentalGroup.map p (F v) (traceClass v γ) := rfl

theorem trace_centralizes [LocallyCompactSpace S] {F : C(S,E)} (v : S) (γ : Path F F)
    (a : FundamentalGroup S v) :
    FundamentalGroup.map F v a * traceClass v γ = traceClass v γ * FundamentalGroup.map F v a := by
  let H : F.Homotopy F :=
    { toContinuousMap := γ.toContinuousMap.uncurry
      map_zero_left := fun z => DFunLike.congr_fun γ.source z
      map_one_left := fun z => DFunLike.congr_fun γ.target z }
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p).symm
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map, hp] at h
  exact End.ext h

theorem trace_mem_center [LocallyCompactSpace S] {F : C(S,E)} (v : S) (γ : Path F F)
    (surj : Function.Surjective (FundamentalGroup.map F v)) :
    traceClass v γ ∈ Subgroup.center (FundamentalGroup E (F v)) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨a,rfl⟩ := surj x
  exact trace_centralizes v γ a

theorem trace_center_preimage [LocallyCompactSpace S] {F : C(S,E)} (v : S) (γ : Path F F)
    (bij : Function.Bijective (FundamentalGroup.map F v)) :
    ∃ a ∈ Subgroup.center (FundamentalGroup S v), FundamentalGroup.map F v a = traceClass v γ := by
  obtain ⟨a,ha⟩ := bij.2 (traceClass v γ)
  refine ⟨a,Subgroup.mem_center_iff.mpr ?_,ha⟩
  intro b
  apply bij.1
  rw [map_mul,map_mul,ha]
  exact trace_centralizes v γ b

abbrev TwoTorus := AddCircle (1:ℝ) × AddCircle (1:ℝ)

/-- Translation on the actual two-torus, expressed in arbitrary coordinates.
There is no requirement that the homeomorphism take the basepoint to zero. -/
def translationLoop (e : S ≃ₜ TwoTorus) {v : S} (F : C(S,E)) (β : Path v v) : Path F F where
  toContinuousMap := (⟨fun z : I × S => F (e.symm (e z.2 - e v + e (β z.1))),
    by fun_prop⟩ : C(I × S,E)).curry
  source' := by ext z; simp
  target' := by ext z; simp

theorem translation_injective (e : S ≃ₜ TwoTorus) {v : S} (F : C(S,E)) (β : Path v v)
    (p : C(E,X)) (fi : Function.Injective (p ∘ F)) (t : I) :
    Function.Injective (p ∘ translationLoop e F β t) := by
  intro x y eq
  have h : e x - e v + e (β t) = e y - e v + e (β t) := e.symm.injective (fi eq)
  exact e.injective (sub_left_inj.mp (add_right_cancel h))

theorem trace_translation (e : S ≃ₜ TwoTorus) {v : S} (F : C(S,E)) (β : Path v v) :
    traceClass v (translationLoop e F β) =
      FundamentalGroup.map F v (FundamentalGroup.fromPath ⟦β⟧) := by
  have he : (translationLoop e F β).map (evaluateAt v E).continuous = β.map F.continuous := by
    apply Path.ext
    funext t
    change F (e.symm (e v - e v + e (β t))) = F (β t)
    simp
  exact End.ext (congrArg Path.Homotopic.Quotient.mk he)

/-- The two algebraic cases used for a positive-genus orientable surface.
The centerless case uses the constant loop. The torus case uses translations. -/
theorem trace_by_embeddings [LocallyCompactSpace S] (p : C(E,X)) {F : C(S,E)}
    (v : S) (γ : Path F F) (fi : Function.Injective (p ∘ F))
    (bij : Function.Bijective (FundamentalGroup.map F v))
    (cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus)) :
    ∃ δ : Path F F, traceClass v γ = traceClass v δ ∧ ∀ t : I, Function.Injective (p ∘ δ t) := by
  obtain ⟨a,ha,ea⟩ := trace_center_preimage v γ bij
  rcases cases with trivial|tor
  · rw [trivial,Subgroup.mem_bot] at ha
    rw [ha,map_one] at ea
    exact ⟨Path.refl _,ea.symm,fun _ => fi⟩
  · obtain ⟨e⟩ := tor
    obtain ⟨β,hβ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    refine ⟨translationLoop e F β,?_,translation_injective e F β p fi⟩
    rw [trace_translation]
    exact ea.symm.trans (congrArg (fun w : Path.Homotopic.Quotient v v =>
      FundamentalGroup.map F v (FundamentalGroup.fromPath w)) hβ.symm)
end SurfaceConcordance.Geometric
