import SurfaceConcordance.FamilyTracks

/-! Transport the same initial lift to every member. The comparison on each
vertical segment works for both directions of each band move. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
    [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    (i : C(X,W)) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)

theorem member_empty : member B ∅ disj sm ef = f := by
  apply ContinuousMap.ext
  intro z
  exact stationary B ∅ ∅ (x:=z) (by simp [support]) 0

include hf in
private theorem initial_projects :
    (p : E → W) ∘ F = i.comp (member B ∅ disj sm ef) := by
  rw [member_empty]
  exact hf

/-- The continuous lift of the member L obtained by transporting from
the empty member along the canonical simultaneous track. -/
def sheet : C(S,E) :=
  ((track B ∅ L disj sm ef).intoAmbient i).terminalLift p hp F
    (initial_projects B disj sm ef i p F hf)

theorem projects : (p : E → W) ∘ sheet B disj L sm ef i p hp F hf =
    i.comp (member B L disj sm ef) :=
  ((track B ∅ L disj sm ef).intoAmbient i).terminalLift_projects p hp F
    (initial_projects B disj sm ef i p F hf)

private def painted : S × I → E :=
  mix B L R F (fun n => (B n).lifted i p hp F hf ((B n).smooth (sm n) ef.contMDiff).continuous)

private theorem painted_cont (y : S) :
    Continuous (fun r : I => painted B L R sm ef i p hp F hf (y,r)) := by
  unfold painted mix
  by_cases h : ∃ n, y ∈ range (B n).j
  · simp only [dite_eq_left h]
    exact ((B h.choose).lifted i p hp F hf
      ((B h.choose).smooth (sm _) ef.contMDiff).continuous).continuous.comp
        (continuous_const.prodMk (smooth_time L R h.choose).continuous)
  · simp only [dite_eq_right h]
    exact continuous_const

private theorem painted_proj (z : S × I) :
    p (painted B L R sm ef i p hp F hf z) = i (draw B L R z) := by
  unfold painted draw mix
  split
  next h =>
    exact (((B h.choose).track ((B h.choose).smooth (sm _) ef.contMDiff).continuous).intoAmbient i).liftFrom_projects
      p hp F hf (z.1,time L R h.choose z.2)
  · exact congrFun hf z.1

private theorem painted_start (y : S) :
    painted B ∅ L sm ef i p hp F hf (y,0) = F y := by
  unfold painted mix
  split
  next h =>
    have z : time ∅ L h.choose 0 = 0 := by simp [time]
    rw [z]
    exact (((B h.choose).track ((B h.choose).smooth (sm _) ef.contMDiff).continuous).intoAmbient i).liftFrom_start
      p hp F hf y
  · rfl

private theorem compare_lift (G : C(S,E)) (hg : (p : E → W) ∘ G = i.comp (member B L disj sm ef))
    (start : ∀ y, painted B L R sm ef i p hp F hf (y,0) = G y) (z : S × I) :
    ((track B L R disj sm ef).intoAmbient i).liftFrom p hp G hg z =
      painted B L R sm ef i p hp F hf z := by
  let A := (track B L R disj sm ef).intoAmbient i
  apply congrFun (hp.eq_of_comp_eq
    ((A.liftFrom p hp G hg).continuous.comp (continuous_const.prodMk continuous_id))
    (painted_cont B L R sm ef i p hp F hf z.1) ?_ 0 ?_) z.2
  · funext r
    exact (A.liftFrom_projects p hp G hg (z.1,r)).trans
      (painted_proj B L R sm ef i p hp F hf (z.1,r)).symm
  · exact (A.liftFrom_start p hp G hg z.1).trans (start z.1).symm

private theorem sheet_formula (y : S) :
    sheet B disj L sm ef i p hp F hf y = painted B ∅ L sm ef i p hp F hf (y,1) :=
  compare_lift B disj ∅ L sm ef i p hp F hf F (initial_projects B disj sm ef i p F hf)
    (painted_start B L sm ef i p hp F hf) (y,1)

theorem sheet_empty : sheet B disj ∅ sm ef i p hp F hf = F := by
  apply ContinuousMap.ext
  intro y
  rw [sheet_formula,← painted_start B ∅ sm ef i p hp F hf y]
  unfold painted mix
  split <;> simp [time]

private theorem sheet_lift (z : S × I) :
    ((track B L R disj sm ef).intoAmbient i).liftFrom p hp
      (sheet B disj L sm ef i p hp F hf) (projects B disj L sm ef i p hp F hf) z =
    painted B L R sm ef i p hp F hf z := by
  apply compare_lift
  intro y
  rw [sheet_formula]
  unfold painted mix
  split
  next h =>
    have z : time L R h.choose 0 = time ∅ L h.choose 1 := by
      by_cases l : h.choose ∈ L <;> by_cases r : h.choose ∈ R <;> simp [time,l,r]
    rw [z]
  · rfl

theorem terminal :
    ((track B L R disj sm ef).intoAmbient i).terminalLift p hp
      (sheet B disj L sm ef i p hp F hf) (projects B disj L sm ef i p hp F hf) =
    sheet B disj R sm ef i p hp F hf := by
  apply ContinuousMap.ext
  intro y
  refine (sheet_lift B disj L R sm ef i p hp F hf (y,1)).trans ?_
  rw [sheet_formula]
  unfold painted mix
  split
  next h =>
    have z : time L R h.choose 1 = time ∅ R h.choose 1 := by
      by_cases l : h.choose ∈ L <;> by_cases r : h.choose ∈ R <;> simp [time,l,r]
    rw [z]
  · rfl

theorem hit (n : ℕ+) (hn : n ∈ L ∆ R) (x : UnitAddCircle) :
    ((track B L R disj sm ef).intoAmbient i).liftFrom p hp
      (sheet B disj L sm ef i p hp F hf) (projects B disj L sm ef i p hp F hf)
      ((B n).point x) = (B n).tubeLift i p hp F hf (center x) := by
  rw [sheet_lift,painted,Patch.point,Patch.site,
    local_mix B disj L R _ _ n (mem_range_self _),
    (time_middle L R n Patch.middle).mpr ⟨hn,rfl⟩]
  exact (B n).at_center i p hp F hf ((B n).smooth (sm n) ef.contMDiff).continuous x

end SurfaceConcordance.Band.Family

