import SurfaceConcordance.MarkedTracks
import SurfaceConcordance.ConcatLocal
import SurfaceConcordance.Reparametrize

/-! Actual marked tracks for the corrected Definition 2.9. Use the given
homotopy in the subgroup cover, flatten its ends, and project it. Lifting
uniqueness also identifies the marked endpoints under gluing and reversal. -/
noncomputable section
namespace SurfaceConcordance
open Filter Topology
variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
namespace Track
open Concat
def collarTime (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1/2)

theorem collarTime_continuous : Continuous collarTime :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

theorem collarTime_zero : ∀ᶠ t in 𝓝 (0:I), collarTime t = 0 := by
  have h : (0:I) < low mid := by change (0:ℝ) < 1/2/2; norm_num
  filter_upwards [gt_mem_nhds h] with t ht
  change (t:ℝ) < 1/2/2 at ht
  exact Set.projIcc_of_le_left zero_le_one (by linarith)

theorem collarTime_one : ∀ᶠ t in 𝓝 (1:I), collarTime t = 1 := by
  have h : high mid < (1:I) := by change ((1:ℝ)/2+1)/2 < 1; norm_num
  filter_upwards [lt_mem_nhds h] with t ht
  change ((1:ℝ)/2+1)/2 < (t:ℝ) at ht
  exact Set.projIcc_of_right_le zero_le_one (by linarith)

variable {f g k : C(S,X)} (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
  {F G : C(S,E)} (hf : (p : E → X) ∘ F = f) (hg : (p : E → X) ∘ G = g)
  (H : F.Homotopy G)

def collaredLift : C(S × I,E) :=
  ⟨fun z => H (collarTime z.2,z.1),
    H.continuous.comp ((collarTime_continuous.comp continuous_snd).prodMk continuous_fst)⟩

theorem collaredLift_zero (s : S) : collaredLift H (s,0) = F s := by
  change H (collarTime 0,s) = _
  rw [collarTime_zero.self_of_nhds,H.apply_zero]

theorem collaredLift_one (s : S) : collaredLift H (s,1) = G s := by
  change H (collarTime 1,s) = _
  rw [collarTime_one.self_of_nhds,H.apply_one]

def ofLiftedHomotopy (hf : (p : E → X) ∘ F = f) (hg : (p : E → X) ∘ G = g)
    (H : F.Homotopy G) : Track f g where
  map := (p.comp (collaredLift H)).prodMk .snd
  bottom := collarTime_zero.mono (fun t ht s => by
    change (p (H (collarTime t,s)),t) = _
    rw [ht,H.apply_zero]
    exact Prod.ext (congrFun hf s) rfl)
  top := collarTime_one.mono (fun t ht s => by
    change (p (H (collarTime t,s)),t) = _
    rw [ht,H.apply_one]
    exact Prod.ext (congrFun hg s) rfl)
  interior _ _ l r := ⟨l,r⟩

theorem liftFrom_ofLiftedHomotopy :
    (ofLiftedHomotopy p hf hg H).liftFrom p hp F hf = collaredLift H :=
  ((ofLiftedHomotopy p hf hg H).liftFrom_unique p hp F hf _
    (fun _ => rfl) (collaredLift_zero H)).symm

theorem terminalLift_ofLiftedHomotopy :
    (ofLiftedHomotopy p hf hg H).terminalLift p hp F hf = G := by
  apply ContinuousMap.ext
  intro s
  exact (DFunLike.congr_fun (liftFrom_ofLiftedHomotopy p hp hf hg H) (s,1)).trans
    (collaredLift_one H s)

variable (A : Track f g) (B : Track g k)

theorem liftFrom_concat (h : A.terminalLift p hp F hf = G) :
    (concat A B).liftFrom p hp F hf =
      paste (A.liftFrom p hp F hf) (B.liftFrom p hp G hg)
        (fun s => (DFunLike.congr_fun h s).trans (B.liftFrom_start p hp G hg s).symm) := by
  symm
  apply (concat A B).liftFrom_unique p hp F hf
  · exact pasted_lift A B p _ _ (A.liftFrom_projects p hp F hf) (B.liftFrom_projects p hp G hg) _
  · intro s
    exact (pasted_lift_initial _ _ _ s).trans (A.liftFrom_start p hp F hf s)

include hf in
theorem terminalLift_concat (h : A.terminalLift p hp F hf = G) :
    (concat A B).terminalLift p hp F hf = B.terminalLift p hp G hg := by
  apply ContinuousMap.ext
  intro s
  exact (DFunLike.congr_fun (liftFrom_concat p hp hf hg A B h) (s,1)).trans
    (pasted_lift_terminal _ _ _ s)

theorem liftFrom_reverse_of_eq (h : A.terminalLift p hp F hf = G) :
    A.reversed.liftFrom p hp G hg = (A.liftFrom p hp F hf).comp (flipMap S) := by
  symm
  apply A.reversed.liftFrom_unique p hp G hg
  · exact A.reversed_lifts p _ (A.liftFrom_projects p hp F hf)
  · intro z
    exact (reversed_lift_bottom _ z).trans (DFunLike.congr_fun h z)

theorem terminalLift_reverse_of_eq (h : A.terminalLift p hp F hf = G) :
    A.reversed.terminalLift p hp G hg = F := by
  apply ContinuousMap.ext
  intro s
  refine (DFunLike.congr_fun (liftFrom_reverse_of_eq p hp hf hg A h) (s,1)).trans ?_
  change A.liftFrom p hp F hf (s,unitInterval.symm 1) = _
  rw [unitInterval.symm_one,A.liftFrom_start]

end Track

namespace EndMark
open Concat
variable [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g : C(S,X)} {v : S} {x : X} {basePath : Path x (f v)}
  {C : SubgroupCover x (surfaceImage f v basePath)}
  (m : EndMark f g v basePath C)

/-- The initial marking of a loop is exactly the preferred lift. -/
def loopMark (f : C(S,X)) (v : S) {x : X} (basePath : Path x (f v))
    (C : SubgroupCover x (surfaceImage f v basePath)) : EndMark f f v basePath C where
  terminal := C.preferred f v basePath
  projects := (C.preferred_spec f v basePath).2.1
  homotopic := ContinuousMap.Homotopic.refl _

theorem exists_marked : ∃ A : Track f g, m.IsMarked A := by
  obtain ⟨H⟩ := m.homotopic
  exact ⟨Track.ofLiftedHomotopy C.projection (C.preferred_spec f v basePath).2.1 m.projects H,
    Track.terminalLift_ofLiftedHomotopy C.projection C.covering
      (C.preferred_spec f v basePath).2.1 m.projects H⟩

theorem loop_of_marked {A B : Track f g} (hA : m.IsMarked A) (hB : m.IsMarked B) :
    (loopMark f v basePath C).IsMarked (concat A B.reversed) := by
  let hf := (C.preferred_spec f v basePath).2.1
  exact (Track.terminalLift_concat C.projection C.covering hf m.projects A B.reversed hA).trans
    (Track.terminalLift_reverse_of_eq C.projection C.covering hf m.projects B hB)

theorem prepend_loop {A : Track f g} {T : Track f f}
    (hT : (loopMark f v basePath C).IsMarked T) (hA : m.IsMarked A) :
    m.IsMarked (concat T A) := by
  let hf := (C.preferred_spec f v basePath).2.1
  exact (Track.terminalLift_concat C.projection C.covering hf hf T A hT).trans hA

end EndMark
end SurfaceConcordance
