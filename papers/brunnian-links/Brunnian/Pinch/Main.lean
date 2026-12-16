module

public import Brunnian.Pinch.Paths
public import Brunnian.Pinch.Based

/-!
# A geometric map to circles with prescribed meridian images

Use the common exterior basepoint and the pinch on each parallel
disk. The induced map takes a genuine chart meridian of each component
to the corresponding coordinate circle, with the prescribed direction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

def parallel (n m : ℕ) : C((roundLink n m).Complement,Wedge () (Fin m)) :=
  (collapse n m).comp ⟨(outside_equiv n m).symm,(outside_equiv n m).symm.continuous⟩

@[simp] theorem parallel_eval {n m : ℕ} (x : ↥(outside n m)) :
    parallel n m (outside_equiv n m x) = collapse n m x := by
  change collapse n m ((outside_equiv n m).symm (outside_equiv n m x)) = _
  rw [Homeomorph.symm_apply_apply]

theorem parallel_map (n m : ℕ) :
    ∃ (b : (roundLink n m).Complement)
      (f : C((roundLink n m).Complement,Wedge () (Fin m)))
      (h : f b = Wedge.base () (Fin m) ()),
      ∀ i, ∃ μ, (roundLink n m).IsMeridian b i μ ∧
        FundamentalGroup.mapOfEq f h μ = loopClass (roseLoop i) := by
  let e := outside_equiv n m
  let f := parallel n m
  have h : f (e (home n m)) = Wedge.base () (Fin m) () :=
    (parallel_eval _).trans (collapse_home n m)
  refine ⟨e (home n m),f,h,fun i => ?_⟩
  let β := (whisker n i).map e.continuous
  let γ := (circuit n i).map e.continuous
  refine ⟨loopClass ((β.trans γ).trans β.symm),?_,?_⟩
  · exact ⟨chart n i,chart_embedding n i,chart_flat n i,chart_center n i,
      e (foot n i),β,γ,fun _ => rfl,rfl⟩
  exact map_whisker f h β γ (roseLoop i) travel travel_continuous travel_zero travel_one
    (fun t => (parallel_eval _).trans (collapse_whisker n i t))
    (fun t => (parallel_eval _).trans (collapse_circuit n i t))

end Brunnian.Pinch
