import SurfaceConcordance.MappingLoops
/-! Interpolating source time in the spatial coordinate and independently
straightening the target clock preserves the relative class of the track. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Filter Topology
open Track Concat
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)}

def collarBlend (r t : I) := Set.Icc.convexComb t (collarTime t) r

theorem collarBlend_continuous : Continuous fun w : I × I => collarBlend w.1 w.2 := by
  apply Continuous.subtype_mk
  change Continuous fun z : I × I =>
    (1 - (z.1 : ℝ)) * (z.2 : ℝ) + (z.1 : ℝ) * (collarTime z.2 : ℝ)
  have c := collarTime_continuous
  fun_prop

theorem relEnds_recollar (A B : Track f g)
    (hb : ∀ z : S × I, B.map z = ((A.map (z.1,collarTime z.2)).1,z.2)) :
    RelEnds A B := by
  let m (w : I × (S × I)) :=
    ((A.map (w.2.1,collarBlend w.1 w.2.2)).1,(A.interpolate w.1 w.2).2)
  have cm : Continuous m := (A.map.continuous.comp (continuous_snd.fst.prodMk
    (collarBlend_continuous.comp (continuous_fst.prodMk continuous_snd.snd)))).fst.prodMk
      A.continuous_interpolate.snd
  have cb (r : I) : Continuous (collarBlend r) := by
    unfold collarBlend
    apply Continuous.subtype_mk
    change Continuous fun t : I => (1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) * (collarTime t : ℝ)
    have c := collarTime_continuous
    fun_prop
  let T (r : I) : Track f g :=
    { map := ⟨fun z => m (r,z),cm.comp (continuous_const.prodMk continuous_id)⟩
      bottom := by
        have h : Tendsto (collarBlend r) (𝓝 0) (𝓝 0) := by
          have e : collarBlend r 0 = 0 := by simp [collarBlend,collarTime_zero.self_of_nhds]
          simpa only [e] using (cb r).tendsto 0
        filter_upwards [h.eventually A.bottom,A.interpolate_bottom] with t ht hs x
        have ex := congrArg Prod.fst (ht x)
        have et := congrArg Prod.snd (hs r x)
        exact Prod.ext ex et
      top := by
        have h : Tendsto (collarBlend r) (𝓝 1) (𝓝 1) := by
          have e : collarBlend r 1 = 1 := by simp [collarBlend,collarTime_one.self_of_nhds]
          simpa only [e] using (cb r).tendsto 1
        filter_upwards [h.eventually A.top,A.interpolate_top] with t ht hs x
        have ex := congrArg Prod.fst (ht x)
        have et := congrArg Prod.snd (hs r x)
        exact Prod.ext ex et
      interior := (A.deform r).interior }
  have ext {U V : Track f g} (e : ∀ z, U.map z = V.map z) : U = V := by
    cases U; cases V
    rw [Track.mk.injEq]
    exact ContinuousMap.ext e
  refine ⟨T,cm,ext ?_,ext ?_⟩
  · intro z
    change m (0,z) = A.map z
    simp [m,collarBlend,interpolate]
  · intro z
    change m (1,z) = B.map z
    simp [m,collarBlend,interpolate,hb]

variable [LocallyCompactSpace S] (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
  (F : C(S,E)) (hf : (p : E → X) ∘ F = f)

theorem loopTrack_recover (A : Track f f) (hA : A.terminalLift p hp F hf = F) :
    RelEnds A (loopTrack p F hf (loopOfTrack p hp F hf A hA)) :=
  relEnds_recollar A _ (fun z => Prod.ext (A.liftFrom_projects p hp F hf (z.1,collarTime z.2)) rfl)

include hp in
theorem loopTrack_trans (γ δ : Path F F) :
    RelEnds (concat (loopTrack p F hf γ) (loopTrack p F hf δ)) (loopTrack p F hf (γ.trans δ)) := by
  have a := loopTrack_terminal p hp F hf γ
  have b := loopTrack_terminal p hp F hf δ
  have e := (terminalLift_concat p hp hf hf _ _ a).trans b
  refine (loopTrack_recover p hp F hf _ e).trans (loopTrack_relEnds p F hf ?_)
  rw [loopOfTrack_concat p hp F hf _ _ a b]
  exact (loopOfTrack_track p hp F hf γ).hcomp (loopOfTrack_track p hp F hf δ)
end SurfaceConcordance.Geometric
