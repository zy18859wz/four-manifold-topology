import EmbeddedSurfaces.Geometry.MarkedVerticalBlock
import Mathlib.Analysis.Convex.PathConnected
import EmbeddedSurfaces.Geometry.SeedSmoothLevelAccess

/-! Nonseparation test for a smooth circle with a marked annular chart.
Connecting its two banks outside the core suffices for path connectedness
of the whole surface complement. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.CollaredCircle
open Seed.SmoothLevel MarkedAnnulusPaths

theorem complement {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    (C : C(Rim.Annulus,X)) (E : IsOpenEmbedding C) (d : ℝ) (hd : 0<d)
    (cross : JoinedIn (Bank.core C)ᶜ (C (1,-d)) (C (1,d))) : IsPathConnected (Bank.core C)ᶜ := by
  let K:=Bank.core C
  have dis (q : Rim.Annulus) (h : q.2≠0) : C q∉K :=
    fun ⟨z,e⟩ => h (congrArg Prod.snd (E.injective e.symm))
  have sub : K ⊆ Bank.openBand C d := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(z,0),⟨mem_univ _,neg_lt_zero.mpr hd,hd⟩,rfl⟩
  have half (a : Set ℝ) (connected : IsPathConnected a) (clean : (0:ℝ)∉a) (q : Rim.Annulus) (hq : q.2∈a) (t : ℝ) (ht : t∈a) :
      JoinedIn Kᶜ (C q) (C (1,t)) := by
    let U:=univ (α:=Circle) ×ˢ a
    have pc : IsPathConnected U := isPathConnected_univ.prod connected
    exact ((pc.image C.continuous).joinedIn _ ⟨q,⟨mem_univ _,hq⟩,rfl⟩ _ ⟨(1,t),⟨mem_univ _,ht⟩,rfl⟩).mono (by
      rintro _ ⟨w,hw,rfl⟩
      exact dis w (fun h => clean (h ▸ hw.2)))
  refine ⟨C (1,-d),dis _ (neg_ne_zero.mpr hd.ne'),?_⟩
  intro x hx
  by_cases h : x∈Bank.closedBand C d
  · obtain ⟨q,_,rfl⟩:=h
    have nz : q.2≠0 := by
      intro e
      exact hx ⟨q.1,congrArg C (Prod.ext rfl e.symm)⟩
    rcases nz.lt_or_gt with n|p
    · exact (half (Iio 0) ((convex_Iio (0:ℝ)).isPathConnected ⟨-d,neg_lt_zero.mpr hd⟩) (by simp) q n (-d) (neg_lt_zero.mpr hd)).symm
    · exact cross.trans (half (Ioi 0) ((convex_Ioi (0:ℝ)).isPathConnected ⟨d,hd⟩) (by simp) q p d hd).symm
  · rcases Bank.reach C E d hd x h 1 with a|b
    · exact a.symm.mono (compl_subset_compl.mpr sub)
    · exact cross.trans (b.symm.mono (compl_subset_compl.mpr sub))

variable {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] [ChartedSpace (Euclid 2) X]
variable {S : C(Cylinder,X)} {d : ℝ} (M : Realization S d)

def chartMap : C(Rim.Annulus,X) :=
  ⟨M.chart.symm,(contMDiffOn_univ.mp (M.onto ▸ M.chart.contMDiffOn_invFun)).continuous⟩
omit [T2Space X] [PathConnectedSpace X] in
theorem chartMap_open : IsOpenEmbedding (chartMap M) := M.chart.symm.toOpenPartialHomeomorph.isOpenEmbedding M.onto
def smoothCore : C(Circle,X) := (chartMap M).comp ((ContinuousMap.id Circle).prodMk (.const Circle (0:ℝ)))

omit [T2Space X] [PathConnectedSpace X] in
def core_homotopy (t : unitInterval) : (S.comp (edgeAt t)).Homotopy (smoothCore M) := by
  let h : (ContinuousMap.const Circle t).Homotopy (ContinuousMap.snd.comp (circleAt M.coord)) := {
    toFun := fun p => Icc.convexComb t ((circleAt M.coord) p.2).2 p.1
    continuous_toFun := by
      apply Continuous.subtype_mk
      change Continuous (fun p : unitInterval×Circle => (1-p.1.val)*t.val + p.1.val*((circleAt M.coord p.2).2:ℝ))
      fun_prop
    map_zero_left := fun _ => Icc.convexComb_zero _ _
    map_one_left := fun _ => Icc.convexComb_one _ _ }
  let H : (edgeAt t).Homotopy (circleAt M.coord) := M.degree.prodMk h
  exact ((ContinuousMap.Homotopy.refl S).comp H).cast rfl (ContinuousMap.ext (fun z => (M.trace (z,0)).symm))

theorem connected (E : IsEmbedding S) (hd : 0<d)
    (out : JoinedIn (S '' {p : Cylinder | 0<p.2 ∧ p.2<1})ᶜ (S upper) (S lower)) :
    IsPathConnected (range (smoothCore M))ᶜ := by
  let B:=chartMap M
  have trace (q : Rim.Annulus) : B q=S (M.coord q) := M.trace _
  have sub : Bank.core B ⊆ S '' {p : Cylinder | 0<p.2 ∧ p.2<1} := by
    rintro _ ⟨θ,rfl⟩
    have m:=M.thin (θ,0)
    exact ⟨_,⟨show (0:ℝ)<(M.coord (θ,0)).2 by linarith [m.1],show ((M.coord (θ,0)).2:ℝ)<1 by linarith [m.2]⟩,(trace _).symm⟩
  have outside : S '' (mid d M.coord)ᶜ ⊆ (Bank.core B)ᶜ := by
    rintro _ ⟨q,hq,rfl⟩ ⟨θ,eqn⟩
    exact hq ⟨(θ,0),⟨mem_univ _,neg_lt_zero.mpr hd,hd⟩,E.injective ((trace _).symm.trans eqn)⟩
  apply complement B (chartMap_open M) d hd
  rw [trace,trace]
  exact ((M.enter.map S.continuous.continuousOn).mono outside).symm.trans
    ((out.mono (compl_subset_compl.mpr sub)).trans ((M.leave.map S.continuous.continuousOn).mono outside).symm)
end EmbeddedSurfaces.Geometry.CollaredCircle
#print axioms EmbeddedSurfaces.Geometry.CollaredCircle.complement
#print axioms EmbeddedSurfaces.Geometry.CollaredCircle.core_homotopy
#print axioms EmbeddedSurfaces.Geometry.CollaredCircle.connected
