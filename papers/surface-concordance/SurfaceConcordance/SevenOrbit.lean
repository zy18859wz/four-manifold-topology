import SurfaceConcordance.SevenRotateSplit
import SurfaceConcordance.SevenPatchLoops

/-! Move the actual circle action along the retained part of a sequence
of connected sums. The action need only exist on the protected orbits. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Geometric Band.Family Set CategoryTheory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {N X W S : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace S]

theorem orbit_in_sum (i : C(X,W)) (g : C(S,N × Ang)) (gi : Function.Injective g)
    (j : N × Ang → X) (K : Set (N × Ang)) (inj : InjOn j K) (cont : ContinuousOn j K)
    (whole : ∀ x θ, ((g x).1,θ) ∈ K)
    (g' : C(S,X)) (eq : ∀ x, j (g x) = g' x) (v : S)
    {y : N × Ang} (base : y = g v)
    (φ : FundamentalGroup (N × Ang) y →* FundamentalGroup W (i (g' v)))
    (h : CarriesLoops (i ∘ j) K φ) (a : FundamentalGroup Ang y.2) :
    ∃ B : Track g' g', Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) = φ (assemble y (1,a)) := by
  subst y
  obtain ⟨l,hl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  let r : I × S → N × Ang := fun z => ((g z.2).1,(g z.2).2 - (g v).2 + l z.1)
  have sub (z) : r z ∈ K := whole z.2 _
  have c : Continuous r := by unfold r; fun_prop
  let F : g'.Homotopy g' := {
    toFun := j ∘ r
    continuous_toFun := cont.comp_continuous c sub
    map_zero_left := fun s => by simp [r,eq]
    map_one_left := fun s => by simp [r,eq] }
  have emb (t : I) : Function.Injective (fun s => F (t,s)) := by
    intro u b e
    have q := inj (sub (t,u)) (sub (t,b)) e
    have ep : (g u).1 = (g b).1 := (congrArg Prod.fst q : (r (t,u)).1 = (r (t,b)).1)
    have er : (g u).2 - (g v).2 + l t = (g b).2 - (g v).2 + l t := congrArg Prod.snd q
    exact gi (Prod.ext ep (sub_left_inj.mp (add_right_cancel er)))
  obtain ⟨B,hB,htr⟩ := realize_loop_trace i g' v F emb
  refine ⟨B,hB,htr.trans ?_⟩
  rw [← orbit_assemble,show a = FundamentalGroup.fromPath ⟦l⟧ from End.ext hl.symm]
  refine (h (l.map (orbitInProduct (g v)).continuous) ((F.evalAt v).map i.continuous)
    (fun u => whole v (l u)) ?_).symm
  intro u
  change i (j ((g v).1,l u)) = i (j ((g v).1,(g v).2 - (g v).2 + l u))
  simp

end SurfaceConcordance.GraphBuild.Separation.Rotate
