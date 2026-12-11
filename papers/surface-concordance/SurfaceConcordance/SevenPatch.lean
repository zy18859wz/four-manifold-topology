import SurfaceConcordance.FamilyEnumeration
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Transport a patch under an ambient change of coordinates on a
prescribed set. The base surface can be replaced off that set. -/
noncomputable section
namespace SurfaceConcordance.Band
open Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(S,X)} {g : C(S,Y)} [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]

theorem Patch.Etale.postcomp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D → X} (hp : Patch.Etale (n:=4) p) {j : X → Y}
    (loc : ∀ x, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (p x)) :
    Patch.Etale (n:=4) (j ∘ p) := by
  refine ⟨fun x => (loc x).contMDiffAt.comp x (hp.smooth x),?_⟩
  intro x
  obtain ⟨q,sq,q0,right,left⟩ := hp.inverse x
  have d := loc x
  have eq := d.localInverse_left_inv d.localInverse_mem_target
  refine ⟨q ∘ d.localInverse,?_,(congrArg q eq).trans q0,?_,?_⟩
  · exact (show ContMDiffAt (𝓡 4) 𝓘(ℝ,D) ∞ q (d.localInverse (j (p x))) by
      rwa [eq]).comp _ d.contMDiffAt_localInverse
  · have tend : Tendsto d.localInverse (𝓝 (j (p x))) (𝓝 (p x)) := by
      simpa only [ContinuousAt,eq] using d.continuousAt_localInverse
    filter_upwards [tend.eventually right,d.localInverse_eventuallyEq_right] with z hz hr
    exact (congrArg j hz).trans hr
  · filter_upwards [(hp.smooth x).continuousAt.eventually d.localInverse_eventuallyEq_left,left]
      with z hz hl
    exact (congrArg q hz).trans hl

variable (j : X → Y) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (agree : EqOn g (j ∘ f) (f ⁻¹' U)) (noNew : g ⁻¹' (j '' U) ⊆ f ⁻¹' U)

namespace Patch
variable (B : Patch f) (inside : range B.P ⊆ U)

/-- The chosen ambient map need be smooth only on a neighbourhood
of each point of the protected set. The set need not be open. -/
def transfer (j : X → Y) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (agree : EqOn g (j ∘ f) (f ⁻¹' U)) (noNew : g ⁻¹' (j '' U) ⊆ f ⁻¹' U)
    (inside : range B.P ⊆ U) : Patch g where
  j := B.j
  op := B.op
  P := ⟨j ∘ B.P,continuous_iff_continuousAt.mpr fun y =>
    (loc _ (inside (mem_range_self y))).contMDiffAt.continuousAt.comp B.P.continuous.continuousAt⟩
  fibers y z := (inj.eq_iff (inside (mem_range_self y))
    (inside (mem_range_self z))).trans (B.fibers y z)
  initial y := (agree (show f (B.j y) ∈ U by rw [B.initial]; exact inside (mem_range_self _))).trans
    (congrArg j (B.initial y))
  clean x hx := by
    obtain ⟨y,hy⟩ := hx
    have hx : f x ∈ U := noNew (show g x ∈ j '' U from ⟨B.P y,inside (mem_range_self y),hy⟩)
    exact B.clean x ⟨y,inj (inside (mem_range_self y)) hx (hy.trans (agree hx))⟩

theorem transfer_smooth [ChartedSpace (Euc 2) S] (h : B.Smooth) :
    (B.transfer j U inj loc agree noNew inside).Smooth :=
  ⟨h.surface,h.space.postcomp (j:=j) fun _ => loc _ (inside (mem_range_self _))⟩

end Patch

namespace Family
variable (B : ℕ+ → Patch f) (inside : ∀ n, range (B n).P ⊆ U)

/-- Postcompose each ambient chart and keep exactly the original
annulus in the source. -/
def transfer (B : ℕ+ → Patch f) (j : X → Y) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (agree : EqOn g (j ∘ f) (f ⁻¹' U)) (noNew : g ⁻¹' (j '' U) ⊆ f ⁻¹' U)
    (inside : ∀ n, range (B n).P ⊆ U) : ℕ+ → Patch g :=
  fun n => (B n).transfer j U inj loc agree noNew (inside n)

local notation "T" => transfer B j U inj loc agree noNew inside

theorem transfer_range (n) : range (T n).P = j '' range (B n).P := Set.range_comp j (B n).P
theorem transfer_active (n) : (T n).active = (B n).active := rfl
theorem transfer_support (L R) : support T L R = support B L R := rfl
theorem transfer_point (n x) : (T n).point x = (B n).point x := rfl

theorem transfer_disjoint
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P)) :
    Pairwise fun i k => Disjoint (range (T i).P) (range (T k).P) := by
  intro i k ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  have e := inj (inside k (mem_range_self b)) (inside i (mem_range_self a)) h
  exact Set.disjoint_left.mp (disj ne) (mem_range_self a) ⟨b,e⟩

theorem transfer_smooth [ChartedSpace (Euc 2) S] (sm : ∀ n, (B n).Smooth) :
    ∀ n, (T n).Smooth :=
  fun n => Patch.transfer_smooth j U inj loc agree noNew (B n) (inside n) (sm n)

theorem transfer_move (n) (x : S) (h : x ∈ range (B n).j) (r : I) :
    (T n).move (x,r) = j ((B n).move (x,r)) := by
  obtain ⟨y,rfl⟩ := h
  exact ((T n).on_patch y r).trans (congrArg j ((B n).on_patch y r).symm)

theorem transfer_draw (L R : Finset ℕ+) (x : S) (h : f x ∈ U) (r : I) :
    draw T L R (x,r) = j (draw B L R (x,r)) := by
  change (if h : ∃ n, x ∈ range (B n).j then
    (T h.choose).move (x,time L R h.choose r) else g x) = j
    (if h : ∃ n, x ∈ range (B n).j then
    (B h.choose).move (x,time L R h.choose r) else f x)
  split
  next a =>
    exact transfer_move j U inj loc agree noNew B inside a.choose x a.choose_spec _
  · exact agree h

theorem draw_outside (L R : Finset ℕ+) (x : S) (h : f x ∉ U) (r : I) :
    draw T L R (x,r) = g x ∧ draw B L R (x,r) = f x := by
  have away : x ∉ support B L R := by
    intro hx
    obtain ⟨n,_,y,_,rfl⟩ := mem_iUnion₂.mp hx
    exact h (inside n (inP B (mem_range_self _)))
  exact ⟨stationary T L R away r,stationary B L R away r⟩

end Family
end SurfaceConcordance.Band
