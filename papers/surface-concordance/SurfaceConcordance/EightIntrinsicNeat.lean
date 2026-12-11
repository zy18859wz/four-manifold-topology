import SurfaceConcordance.EightIntrinsicRank
import SurfaceConcordance.BandSixHomotopy
/-! The smooth immersion condition on the quotient band has no reference
to the other surface. The two set equalities force a neat germ. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open GraphBuild.Cyclic (sample sample_cont toAnn_fiber toAnn_rim)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    [IsManifold (𝓡 3) ∞ M] {B : C(Klein.Mobius,M)} {T : Set M}

/-- The canonical quotient parametrization, with no extra data off the strip. -/
def draw (B : C(Klein.Mobius,M)) : Cylinder → M := B ∘ sample

/-- Smooth embedded Möbius band, expressed in the standard local cover
coordinates of its model. Smoothness at a boundary point means smooth
extension of the germ across the line in these coordinates. -/
def Embedded (B : C(Klein.Mobius,M)) : Prop :=
  IsEmbedding B ∧ ∀ x ∈ domain, ∃ g : Plane → M,
    g =ᶠ[𝓝[domain] x] draw B ∘ angular ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Plane) (𝓡 3) ∞ g y) ∧
    Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡 3) g x)

def Collars (T : Set M) (B : C(Klein.Mobius,M)) : Prop :=
  ∀ z ∈ range Klein.rim, CollarAt T (range B) (B z)

omit [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M] in
theorem hit (cut : B ⁻¹' T = range Klein.rim) (x : Cylinder) (hx : x ∈ strip) :
    draw B x ∈ T ↔ x.2 = -1 ∨ x.2 = 1 := by
  change sample x ∈ B ⁻¹' T ↔ _
  rw [cut]
  exact toAnn_rim _ hx

omit [IsManifold (𝓡 3) ∞ M] in
theorem neat (emb : Embedded B) (cut : B ⁻¹' T = range Klein.rim)
    (collars : Collars T B) : NeatBand (draw B) T := by
  refine ⟨(B.continuous.comp sample_cont).continuousOn,
    fun x hx y hy => emb.1.injective.eq_iff.trans (toAnn_fiber x hx y hy),hit cut,?_⟩
  intro x hx
  obtain ⟨g,eq,sm,rank⟩ := emb.2 x hx
  refine ⟨g,eq,sm,rank,?_⟩
  intro bd
  have edge : x.2 = -1 ∨ x.2 = 1 := (strip_frontier _).mp bd
  have atx : g x = B (sample (angular x)) := eq.eq_of_nhdsWithin hx
  obtain ⟨u,z,loc,iu,uz,ts,ks⟩ := collars (sample (angular x)) ((toAnn_rim _ hx).mpr edge)
  have ug := uz.trans atx.symm
  let chart := Function.invFun u
  have germ : ∀ᶠ p in 𝓝 (g x), p ∈ range u :=
    loc.isOpenMap.isOpen_range.mem_nhds ⟨z,ug⟩
  have coords : ∀ᶠ p in 𝓝 (g x), ContMDiffAt (𝓡 3) 𝓘(ℝ,Triple) ∞ chart p ∧
      (p ∈ T ↔ (chart p).2.2 = 0) ∧
      (p ∈ range B ↔ (chart p).2.1 = 0 ∧ (chart p).2.2 ≤ 0) := by
    filter_upwards [germ] with p hp
    obtain ⟨w,rfl⟩ := hp
    refine ⟨inverse_at loc iu _,?_⟩
    rw [show chart (u w) = w from Function.leftInverse_invFun iu _]
    exact ⟨ts w,ks w⟩
  have a := coords.self_of_nhds.1
  have sg := sm.self_of_nhds
  let q := chart ∘ g
  have sq : ContDiffAt ℝ ∞ q x := (a.comp x sg).contDiffAt
  have ir : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ,Triple) chart (g x)) := by
    rw [← ug]
    have de : mfderiv (𝓡 3) 𝓘(ℝ,Triple) chart (u z) =
        mfderiv (𝓡 3) 𝓘(ℝ,Triple) (loc z).localInverse (u z) := by
      apply Filter.EventuallyEq.mfderiv_eq
      filter_upwards [(loc z).localInverse_eventuallyEq_right] with p hp
      exact (congrArg chart hp.symm).trans (Function.leftInverse_invFun iu _)
    rw [de]
    exact (loc z).localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp) |>.injective
  have iq : Function.Injective (fderiv ℝ q x) := by
    have h : Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Triple) q x) := by
      rw [mfderiv_comp x (a.mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp))]
      exact ir.comp rank
    rw [mfderiv_eq_fderiv] at h
    exact h
  have chart_on := sg.continuousAt.eventually coords
  have good : ∀ᶠ y in 𝓝 x, y ∈ domain → g y = draw B (angular y) :=
    eventually_nhdsWithin_iff.mp eq
  have face (y : Plane) (h : g y = draw B (angular y)) : g y ∈ range B := ⟨_,h.symm⟩
  have vanish : ∀ᶠ y in 𝓝[domain] x, (q y).2.1 = 0 := by
    filter_upwards [eq,chart_on.filter_mono nhdsWithin_le_nhds] with y e c
    exact (c.2.2.mp (face y e)).1
  have n := rank_normal hx q (sq.differentiableAt (by simp)) iq vanish
  let F := fun p => (chart p).2.2
  have sproj : ContMDiff 𝓘(ℝ,Triple) 𝓘(ℝ,ℝ) ∞ (fun w : Triple => w.2.2) :=
    (show ContDiff ℝ ∞ (fun w : Triple => w.2.2) by fun_prop).contMDiff
  refine ⟨F,coords.mono (fun p hp => (sproj _).comp p hp.1),coords.mono (fun p hp => hp.2.1),
    side (F:=F ∘ g) sq.snd.snd edge ?_ ?_ n,n⟩
  · have l : Tendsto (fun a => (a,x.2)) (𝓝 x.1) (𝓝 x) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [l.eventually chart_on,l.eventually good] with a h k
    apply h.2.1.mp
    have b : angular (a,x.2) ∈ strip := ⟨mem_univ _,hx.2⟩
    rw [k b]
    exact (hit cut _ b).mpr edge
  · filter_upwards [good,chart_on] with y h k
    exact fun hy => (k.2.2.mp (face y (h hy))).2

end SurfaceConcordance.Band.Intrinsic
