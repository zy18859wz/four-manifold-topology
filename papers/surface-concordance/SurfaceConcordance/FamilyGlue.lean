import SurfaceConcordance.MoveRealize
import SurfaceConcordance.GenericConcat
import Mathlib.Data.Finset.SymmDiff

/-! Superposition on one fixed source. Membership in a patch does not
depend on either endpoint. Only finitely many patches move. -/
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

def time (i : ℕ+) (t : I) : I :=
  if i ∈ L then (if i ∈ R then 1 else unitInterval.symm t)
  else if i ∈ R then t else 0

theorem smooth_time (i : ℕ+) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (time L R i) := by
  unfold time
  by_cases a : i ∈ L <;> by_cases b : i ∈ R <;> simp only [a,b,↓reduceIte] <;>
    first | exact contMDiff_const | exact contMDiff_id | exact smooth_flip

theorem middle_flip : unitInterval.symm Patch.middle = Patch.middle := by
  apply Subtype.ext
  change (1:ℝ) - 1/2 = 1/2
  norm_num

theorem time_middle (i : ℕ+) (t : I) :
    time L R i t = Patch.middle ↔ i ∈ L ∆ R ∧ t = Patch.middle := by
  have z : (0:I) ≠ Patch.middle := by intro e; have := congrArg Subtype.val e; norm_num [Patch.middle] at this
  have o : (1:I) ≠ Patch.middle := by intro e; have := congrArg Subtype.val e; norm_num [Patch.middle] at this
  have s : unitInterval.symm t = Patch.middle ↔ t = Patch.middle := by
    rw [← unitInterval.symm_inj,unitInterval.symm_symm,middle_flip]
  by_cases a : i ∈ L <;> by_cases b : i ∈ R <;>
    simp [time,Finset.mem_symmDiff,a,b,z,o,s]

def mix {Y : Type*} (base : S → Y) (v : ℕ+ → S × I → Y) (z : S × I) : Y :=
  if h : ∃ i, z.1 ∈ range (B i).j then v h.choose (z.1,time L R h.choose z.2) else base z.1

def draw := mix B L R f (fun i => (B i).move)

include disj in
theorem same {i j : ℕ+} {x : X} (h : x ∈ range (B i).P) (k : x ∈ range (B j).P) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (disj ne) h k

theorem inP {i : ℕ+} {x : S} (h : x ∈ range (B i).j) : f x ∈ range (B i).P := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,((B i).initial a).symm⟩

include disj in
theorem local_mix {Y : Type*} (base : S → Y) (v : ℕ+ → S × I → Y)
    (i : ℕ+) {x : S} (h : x ∈ range (B i).j) (t : I) :
    mix B L R base v (x,t) = v i (x,time L R i t) := by
  have ex : ∃ j, x ∈ range (B j).j := ⟨i,h⟩
  simp only [mix,dite_eq_left ex,same B disj (inP B ex.choose_spec) (inP B h)]

include disj in
theorem local_draw (i : ℕ+) {x : S} (h : x ∈ range (B i).j) (t : I) :
    draw B L R (x,t) = (B i).move (x,time L R i t) :=
  local_mix B disj L R _ _ i h t

def support := ⋃ i ∈ (L ∪ R : Finset ℕ+), (B i).active

theorem support_compact : IsCompact (support B L R) :=
  (L ∪ R : Finset ℕ+).finite_toSet.isCompact_biUnion fun i _ => (B i).active_compact

theorem stationary {x : S} (hx : x ∉ support B L R) (t : I) : draw B L R (x,t) = f x := by
  unfold draw mix
  split
  next e =>
    by_cases h : e.choose ∈ L ∪ R
    · exact (B e.choose).stationary _ _ (fun a => hx (mem_iUnion₂.mpr ⟨_,h,a⟩))
    · rw [show time L R e.choose t = 0 by
        unfold time
        rw [ite_eq_right (show e.choose ∉ L from fun a => h (Finset.mem_union_left _ a)),
          ite_eq_right (show e.choose ∉ R from fun a => h (Finset.mem_union_right _ a))]]
      exact (B _).at_zero x
  · rfl

include disj in
theorem draw_in (i : ℕ+) (x : S) (t : I) :
    draw B L R (x,t) ∈ range (B i).P ↔ x ∈ range (B i).j := by
  have aux (n : ℕ+) (h : x ∈ range (B n).j) : draw B L R (x,t) ∈ range (B n).P := by
    rw [local_draw B disj L R n h]
    obtain ⟨a,rfl⟩ := h
    exact ⟨_,((B n).on_patch a _).symm⟩
  refine ⟨fun h => ?_,aux i⟩
  by_cases e : ∃ j, x ∈ range (B j).j
  · obtain ⟨j,hj⟩ := e
    rwa [same B disj h (aux j hj)]
  · exact (B i).clean _ (by simpa only [draw,mix,dite_eq_right e] using h)

variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

include disj sm ef in
theorem smooth : ContMDiff (cyl 2) (𝓡 4) ∞ (draw B L R) := by
  rintro ⟨x,t⟩
  by_cases e : ∃ j, x ∈ range (B j).j
  · obtain ⟨i,h⟩ := e
    apply (((B i).smooth (sm i) ef.contMDiff).comp
      (contMDiff_fst.prodMk ((smooth_time L R i).comp contMDiff_snd))).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((B i).op.isOpen_range.mem_nhds h)]
      with z hz using local_draw B disj L R i hz _
  · have no : x ∉ support B L R := by
      intro h
      obtain ⟨i,_,y,_,ey⟩ := mem_iUnion₂.mp h
      exact e ⟨i,y,ey⟩
    apply (ef.contMDiff.comp contMDiff_fst).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((support_compact B L R).isClosed.isOpen_compl.mem_nhds no)] with z hz using
      stationary B L R hz _

end SurfaceConcordance.Band.Family
