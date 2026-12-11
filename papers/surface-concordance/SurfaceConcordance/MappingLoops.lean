import SurfaceConcordance.RelativeOperations

/-! Compact-open loops upstairs give collared marked tracks downstairs. Taking
the prescribed lift of any closed marked track recovers its mapping-space
loop, with homotopy inverses after passing to the relative classes. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Filter Topology
open Track Concat
variable {S X E : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [TopologicalSpace X] [TopologicalSpace E] {f : C(S,X)}
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E))
    (hf : (p : E → X) ∘ F = f)

def loopHomotopy {F : C(S,E)} (γ : Path F F) : F.Homotopy F where
  toContinuousMap := γ.toContinuousMap.uncurry
  map_zero_left s := DFunLike.congr_fun γ.source s
  map_one_left s := DFunLike.congr_fun γ.target s

def loopTrack (γ : Path F F) : Track f f :=
  ofLiftedHomotopy p hf hf (loopHomotopy γ)

theorem loopTrack_map (γ : Path F F) (z : S × I) :
    (loopTrack p F hf γ).map z = (p (γ (collarTime z.2) z.1),z.2) := rfl

theorem loopTrack_terminal (γ : Path F F) : (loopTrack p F hf γ).terminalLift p hp F hf = F :=
  terminalLift_ofLiftedHomotopy p hp hf hf (loopHomotopy γ)

theorem loopTrack_relEnds {γ δ : Path F F} (h : γ.Homotopic δ) :
    RelEnds (loopTrack p F hf γ) (loopTrack p F hf δ) := by
  obtain ⟨H⟩ := h
  refine ⟨fun r => loopTrack p F hf (H.eval r),?_,?_,?_⟩
  · have hc : Continuous fun z : I × (S × I) => H (z.1,collarTime z.2.2) :=
      H.continuous.comp (continuous_fst.prodMk (collarTime_continuous.comp continuous_snd.snd))
    exact (p.continuous.comp (continuous_eval.comp (hc.prodMk continuous_snd.fst))).prodMk
      continuous_snd.snd
  · exact congrArg (loopTrack p F hf) H.eval_zero
  · exact congrArg (loopTrack p F hf) H.eval_one

variable (A : Track f f) (hA : A.terminalLift p hp F hf = F)

def loopOfTrack (hA : A.terminalLift p hp F hf = F) : Path F F where
  toContinuousMap := ((A.liftFrom p hp F hf).comp .prodSwap).curry
  source' := ContinuousMap.ext (A.liftFrom_start p hp F hf)
  target' := hA

theorem loopOfTrack_track (γ : Path F F) :
    (loopOfTrack p hp F hf (loopTrack p F hf γ) (loopTrack_terminal p hp F hf γ)).Homotopic γ := by
  let η := γ.reparam collarTime collarTime_continuous collarTime_zero.self_of_nhds
    collarTime_one.self_of_nhds
  have e : loopOfTrack p hp F hf (loopTrack p F hf γ) (loopTrack_terminal p hp F hf γ) = η := by
    apply Path.ext
    funext t
    apply ContinuousMap.ext
    intro s
    exact DFunLike.congr_fun (liftFrom_ofLiftedHomotopy p hp hf hf (loopHomotopy γ)) (s,t)
  rw [e]
  exact ⟨(Path.Homotopy.reparam γ collarTime collarTime_continuous collarTime_zero.self_of_nhds
    collarTime_one.self_of_nhds).symm⟩

theorem loopOfTrack_concat (B : Track f f) (hA : A.terminalLift p hp F hf = F)
    (hB : B.terminalLift p hp F hf = F) :
    loopOfTrack p hp F hf (concat A B) ((terminalLift_concat p hp hf hf A B hA).trans hB) =
    (loopOfTrack p hp F hf A hA).trans (loopOfTrack p hp F hf B hB) := by
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro x
  refine (DFunLike.congr_fun (liftFrom_concat p hp hf hf A B hA) (x,t)).trans ?_
  change (if t ≤ mid then A.liftFrom p hp F hf (x,unlow t) else B.liftFrom p hp F hf (x,unhigh t)) =
    ((loopOfTrack p hp F hf A hA).trans (loopOfTrack p hp F hf B hB)) t x
  rw [Path.trans_apply]
  by_cases h : (t : ℝ) ≤ 1/2
  · rw [ite_eq_left (show t ≤ mid from h),dite_eq_left h]
    exact congrArg (fun r => A.liftFrom p hp F hf (x,r)) (Set.projIcc_of_mem zero_le_one _)
  · rw [ite_eq_right (show ¬t ≤ mid from h),dite_eq_right h]
    exact congrArg (fun r => B.liftFrom p hp F hf (x,r)) (Set.projIcc_of_mem zero_le_one _)
end SurfaceConcordance.Geometric
