import SurfaceConcordance.GraphBuildSeparate
import SurfaceConcordance.CoherentFamily

/-! Reuse the actual smooth height profile to separate neat bands. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

def zero (f : C(S,N)) : C(S,N × Ang) := ⟨fun y => (f y,0),f.continuous.prodMk continuous_const⟩

def radius : Scale := Scale.small (1/8) (by norm_num)

def tube (H : C(N,ℝ)) (n : ℕ) : C(N × ℝ,N × Ang) :=
  ⟨fun z => shift H 1 (z.1,angle (height n + radius z.2)),by
    have c : Continuous radius := radius.smooth.continuous
    exact (shift H 1).continuous.comp (continuous_fst.prodMk
      ((AddCircle.isCoveringMap_coe (1:ℝ)).continuous.comp
        (continuous_const.add (c.comp continuous_snd))))⟩

variable (H : C(N,ℝ)) (n : ℕ) (f : C(S,N)) (b : Cylinder → N)

theorem tube_proj (z : N × ℝ) : (tube H n z).1 = z.1 := rfl

theorem tube_middle (x : N) :
    tube H n (x,0) = shift H 1 (x,angle (height n)) := by
  change shift H 1 (x,angle (height n + radius 0)) = _
  rw [radius.zero,add_zero]

theorem tube_flat (x : N) (hx : H x = height n) :
    tube H n (x,0) = (x,0) := by rw [tube_middle,← hx,shift_graph]

theorem tube_locus :
    locus (tube H n) b = placed H n (b '' strip) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,angle (height n)),⟨hx,rfl⟩,(tube_middle _ _ _).symm⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change y = angle (height n) at hy
    subst y
    exact ⟨x,hx,tube_middle _ _ _⟩

theorem trace_sub : trace (tube H n) (zero f) ⊆ range f := by
  rintro x ⟨y,h⟩
  exact ⟨y,congrArg (Prod.fst (β:=Ang)) h⟩

theorem trace_iff (x : N) (hx : H x = height n) :
    x ∈ trace (tube H n) (zero f) ↔ x ∈ range f := by
  refine ⟨fun h => trace_sub _ _ _ h,?_⟩
  rintro ⟨y,rfl⟩
  exact ⟨y,(tube_flat _ _ _ hx).symm⟩

variable {H n f b}
variable {A : Set N} (ha : IsOpen A) (flatH : ∀ p ∈ A, H p = height n)
    (rim : b '' strip ∩ range f ⊆ A)

include ha flatH rim in
theorem near : NearMiddle (tube H n) (zero f) b := by
  refine ⟨f ⁻¹' A,ha.preimage f.continuous,?_,fun z hz => ⟨f z,(tube_flat _ _ _ (flatH _ hz)).symm⟩⟩
  rintro y ⟨x,hx,e⟩
  have h : x = f y := congrArg (Prod.fst (β:=Ang)) e
  exact rim ⟨h ▸ hx,mem_range_self y⟩

include ha flatH rim in
theorem neat [ChartedSpace (Euc 3) N] (orig : NeatBand b (range f)) :
    NeatBand b (trace (tube H n) (zero f)) := by
  refine ⟨orig.cont,orig.fib,?_,?_⟩
  · intro x hx
    rw [← orig.seam x hx]
    exact ⟨fun p => trace_sub _ _ _ p,
      fun p => (trace_iff _ _ _ _ (flatH _ (rim ⟨mem_image_of_mem _ hx,p⟩))).mpr p⟩
  intro x hx
  obtain ⟨g,ge,gs,gi,tr⟩ := orig.immersion x hx
  refine ⟨g,ge,gs,gi,?_⟩
  intro bd
  obtain ⟨a,sa,cut,side,rank⟩ := tr bd
  refine ⟨a,sa,?_,side,rank⟩
  have eq : g x = b (angular x) := ge.eq_of_nhdsWithin hx
  have gx : g x ∈ A := by
    rw [eq]
    exact rim ⟨mem_image_of_mem _ hx,(orig.seam _ hx).mpr ((strip_frontier _).mp bd)⟩
  filter_upwards [ha.mem_nhds gx,cut] with y hy hc
  exact (trace_iff _ _ _ _ (flatH _ hy)).trans hc

end SurfaceConcordance.GraphBuild.Separation
