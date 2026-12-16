module

public import Brunnian.AppendixTube.Basic

/-!
# Smooth inverse on a tubular chart

The inverse is taken as a total function, with no assertion away from
the chart image. Openness gives a local right inverse. Smoothness on
the image follows from the immersion test for differentiability of a
map into the parametrizing manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

local instance : Nonempty (S n × ℂ) :=
  ⟨⟨⟨EuclideanSpace.single 0 1,by simp⟩,0⟩⟩

def inverse (i : Fin m) := invFun (T.map i)

@[simp] theorem inverse_left (i : Fin m) (x : S n × ℂ) :
    T.inverse i (T.map i x) = x :=
  leftInverse_invFun (T.op i).injective x

theorem inverse_right (i : Fin m) (x : S n × ℂ) :
    ∀ᶠ y in 𝓝 (T.map i x), T.map i (T.inverse i y) = y := by
  filter_upwards [(T.op i).isOpen_range.mem_nhds (mem_range_self x)] with y h
  exact invFun_eq h

theorem inverse_continuous (i : Fin m) (x : S n × ℂ) :
    ContinuousAt (T.inverse i) (T.map i x) := by
  rw [← (T.op i).continuousAt_iff,
    show T.inverse i ∘ T.map i = id from funext (T.inverse_left i)]
  exact continuousAt_id

theorem inverse_smooth (h : T.Smooth) (i : Fin m) (x : S n × ℂ) :
    ContMDiffAt (𝓡 (n+2)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (T.inverse i) (T.map i x) := by
  apply (ContMDiffAt.iff_comp_isImmersionAt ((h i).isImmersion.isImmersionAt _)).mpr
  exact ⟨T.inverse_continuous i x,contMDiffAt_id.congr_of_eventuallyEq (T.inverse_right i x)⟩

end Brunnian.AppendixTube.Tubes
