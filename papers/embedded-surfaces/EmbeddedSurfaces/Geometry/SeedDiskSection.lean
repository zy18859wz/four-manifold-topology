import EmbeddedSurfaces.Geometry.SeedDiskWhiskers
import EmbeddedSurfaces.Geometry.SeedDiskOrder
import EmbeddedSurfaces.Geometry.RimTubeTwist

/-! A normal parallel on the entire disk-surgered surface. The constant real
normal in a local long-knot tube is scaled so that it agrees exactly with
vertical translation on both ends, and thus patches at every disk
simultaneously. -/
noncomputable section
open Set Function Filter Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskSection
open DiskHistory DiskChart DiskTransport Rim RimIncidence OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (T : ∀ i, FramedTube (s i))

private abbrev A (i : Fin g) := diskAnnulus i p L
private abbrev B (i : Fin g) := block i p L

private theorem ambient_core (i : Fin g) (c : Annulus) :
    roundMap p L g ((A p L i).symm c) = B p L i (annulusMap straight c) :=
  annulusOfBlock_inverse .. 

private theorem core_parameter (i : Fin g) (c : Annulus) :
    A p L i ((A p L i).symm c) = c := (A p L i).right_inv (mem_univ c)

private theorem onChart {i : Fin g} {q : surface g} (hq : q ∈ (A p L i).source) :
    roundMap p L g q = B p L i (annulusMap straight (A p L i q)) :=
  annulusOfBlock_compatible _ _ _ _ _ hq

/-- The actual terminal map, evaluated on the original, parametrized disk
annulus. The source point and the long-arc parameter are both fixed. -/
theorem preliminary_annulus (i : Fin g) (c : Annulus) :
    preliminary p L arcs ((A p L i).symm c) = B p L i (c.1,(arcs i).arc c.2) := by
  let ids := (List.finRange g).erase i
  let q := (A p L i).symm c
  have old : stage p L arcs ids q = roundMap p L g q := by
    apply Bare.iterate_off
    intro j hj
    have hji : i ≠ j := by rintro rfl; exact (List.nodup_finRange g).not_mem_erase hj
    exact Set.disjoint_left.mp (disjoint_targets i p L hji)
      ((ambient_core p L i c).symm ▸ (block i p L).map_source (block_full i p L ▸ mem_univ _))
  rw [← expose p L arcs i]
  unfold stage Bare.iterate
  rw [List.foldl_append]
  change Bare.replace (stage p L arcs ids) (B p L i) (arcs i) q = _
  have eqn : stage p L arcs ids q = B p L i (annulusMap straight c) :=
    old.trans (ambient_core p L i c)
  have hi := (B p L i).map_source (block_full i p L ▸ mem_univ (annulusMap straight c))
  rw [Bare.on_block _ _ _ (eqn ▸ hi)]
  unfold Bare.read
  have inv : (B p L i).symm ((B p L i) (annulusMap straight c)) = annulusMap straight c :=
    (B p L i).left_inv (block_full i p L ▸ mem_univ _)
  rw [eqn,inv]
  rfl

private theorem distinct {i j : Fin g} {q : surface g} (hi : q ∈ (A p L i).source)
    (hj : q ∈ (A p L j).source) : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (disjoint_targets i p L h) hi hj

private def column (x : surface g) (r : ℝ) := liftAt p L x.val r

private theorem block_real_change (i : Fin g) (z : Circle) (u r : ℝ) :
    B p L i (z,u,(r:ℂ)) = (Rim.puncture p L).symm
      (forward i (Polar.beta (band i) u, (z:ℂ).re, (z:ℂ).im),r) := by
  rw [block_formula,Polar.block_real]

private theorem real_column (i : Fin g) {x : surface g} (hx : x ∈ (A p L i).source) (r : ℝ) :
    B p L i ((A p L i x).1,(A p L i x).2,(r:ℂ)) = column p L x r := by
  let a := A p L i x
  have h : (Rim.puncture p L).symm (x.val,0) = B p L i (a.1,a.2,((0:ℝ):ℂ)) := onChart p L hx
  rw [block_real_change] at h ⊢
  exact congrArg (fun v : Space => (Rim.puncture p L).symm (v,r))
    (congrArg Prod.fst ((Rim.puncture p L).symm.injOn (by simp) (by simp) h)).symm

private theorem block_column_mem {x : surface g} (i : Fin g) (r : ℝ) :
    column p L x r ∈ (B p L i).target ↔ x ∈ (A p L i).source := by
  constructor
  · intro h
    let a := (B p L i).symm (column p L x r)
    have e : (Rim.puncture p L).symm
        (forward i (Polar.chart (band i) a).1,a.2.2.re) = (Rim.puncture p L).symm (x.val,r) :=
      (B p L i).right_inv h
    have hx := congrArg Prod.fst ((Rim.puncture p L).symm.injOn (by simp) (by simp) e)
    change forward i (Polar.chart (band i) a).1 = x.val at hx
    let b : Block := (a.1,a.2.1,⟨0,a.2.2.im⟩)
    have eb : B p L i b = roundMap p L g x := by
      change (Rim.puncture p L).symm (forward i (Polar.chart (band i) a).1,0) = _
      rw [hx]; rfl
    change roundMap p L g x ∈ (B p L i).target
    rw [← eb]
    exact (B p L i).map_source (block_full i p L ▸ mem_univ _)
  · intro hx
    rw [← real_column p L i hx r]
    exact (B p L i).map_source (block_full i p L ▸ mem_univ _)

private def scaled (i : Fin g) (r : unitInterval) : ℂ := ((r.val/(s i).d : ℝ):ℂ)

private theorem small (i : Fin g) (r : unitInterval) : ‖scaled arcs s i r‖ < 2 := by
  have d1 : 1 < (s i).d := (s i).large.trans_lt (s i).hr
  rw [scaled,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg r.property.1 (s i).hd.le)]
  rw [div_lt_iff₀ (s i).hd]; linarith [r.property.2]

private def localValue (i : Fin g) (x : surface g) (r : unitInterval) :=
  let a := A p L i x
  B p L i (a.1,(T i).tube (a.2,scaled arcs s i r))

private theorem local_tail (i : Fin g) {x : surface g} (hx : x ∈ (A p L i).source)
    (r : unitInterval) (far : (s i).d ≤ |(A p L i x).2|) :
    localValue p L arcs s T i x r = column p L x r.val := by
  dsimp only [localValue]
  rw [(T i).ends _ far _ (small arcs s i r)]
  have e : (s i).d • scaled arcs s i r = ((r.val:ℝ):ℂ) := by
    simp [scaled,Complex.real_smul,div_eq_mul_inv,mul_left_comm,(s i).hd.ne']
  rw [e]; exact real_column p L i hx r.val

/-- The closed region in the surface on which the chart correction can be
nonzero. It is compact and lies inside the open disk annulus. -/
def core (i : Fin g) : Set (surface g) :=
  (A p L i).symm '' (univ ×ˢ Icc (-(s i).d) (s i).d)

private theorem compact_core (i : Fin g) : IsCompact (core p L arcs s i) :=
  (isCompact_univ.prod isCompact_Icc).image
    (continuousOn_univ.mp (show ContinuousOn (A p L i).symm univ from
      (A p L i).contMDiffOn_invFun.continuousOn))

private theorem core_in (i : Fin g) : core p L arcs s i ⊆ (A p L i).source := by
  rintro _ ⟨a,_,rfl⟩
  exact (A p L i).map_target (mem_univ _)

private theorem far_of_not_core (i : Fin g) {x : surface g} (hx : x ∈ (A p L i).source)
    (h : x ∉ core p L arcs s i) : (s i).d ≤ |(A p L i x).2| := by
  by_contra! hf
  exact h ⟨A p L i x,⟨mem_univ _,abs_le.mp hf.le⟩,(A p L i).left_inv hx⟩

/-- A single normal parallel with variable radius on the parametrized
surface. On an untouched part it is literal vertical translation. -/
def parallel (x : surface g) (r : unitInterval) : StandardSphere 4 := by
  classical
  exact if h : ∃ i, x ∈ (A p L i).source then localValue p L arcs s T h.choose x r
    else column p L x r.val

theorem parallel_local {x : surface g} (i : Fin g) (hx : x ∈ (A p L i).source) (r : unitInterval) :
    parallel p L arcs s T x r = localValue p L arcs s T i x r := by
  classical
  have h : ∃ j, x ∈ (A p L j).source := ⟨i,hx⟩
  simp only [parallel,dite_eq_left h,distinct p L h.choose_spec hx]

/-- Outside all closed modification cores the same global parallel is
ordinary translation in the fourth coordinate. -/
theorem parallel_outside {x : surface g} (out : ∀ i, x ∉ core p L arcs s i) (r : unitInterval) :
    parallel p L arcs s T x r = liftAt p L x.val r.val := by
  classical
  by_cases h : ∃ i, x ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := h
    rw [parallel_local p L arcs s T i hi]
    exact local_tail p L arcs s T i hi r (far_of_not_core p L arcs s i hi (out i))
  · simp [parallel,h,column]

theorem parallel_zero (x : surface g) : parallel p L arcs s T x 0 = preliminary p L arcs x := by
  classical
  by_cases h : ∃ i, x ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := h
    rw [parallel_local p L arcs s T i hi]
    have e := preliminary_annulus p L arcs i (A p L i x)
    have c : (A p L i).symm (A p L i x) = x := (A p L i).left_inv hi
    rw [c] at e
    simpa [localValue,scaled,(T i).center] using e.symm
  · rw [parallel_outside p L arcs s T (fun i hi => h ⟨i,core_in p L arcs s i hi⟩)]
    symm; apply Bare.iterate_off
    exact fun i _ hi => h ⟨i,hi⟩


private theorem scaled_in (i : Fin g) (r : unitInterval) (u : ℝ) :
    (u,scaled arcs s i r) ∈ (T i).tube.source := by
  rw [(T i).domain]
  exact ⟨mem_univ _,by simpa [Metric.mem_ball] using small arcs s i r⟩

private theorem parallel_chart_iff {x : surface g} (r : unitInterval) (i : Fin g) :
    parallel p L arcs s T x r ∈ (B p L i).target ↔ x ∈ (A p L i).source := by
  classical
  by_cases h : ∃ j, x ∈ (A p L j).source
  · obtain ⟨j,hj⟩ := h
    rw [parallel_local p L arcs s T j hj]
    have hh : localValue p L arcs s T j x r ∈ (B p L j).target :=
      (B p L j).map_source (block_full j p L ▸ mem_univ _)
    constructor
    · intro hi
      have e : j=i := by by_contra hn; exact Set.disjoint_left.mp (disjoint_targets j p L hn) hh hi
      exact e ▸ hj
    · intro hi; exact distinct p L hj hi ▸ hh
  · rw [parallel_outside p L arcs s T (fun j hj => h ⟨j,core_in p L arcs s j hj⟩)]
    exact block_column_mem p L i r.val

/-- Every positive radius misses the entire final embedded surface. -/
theorem parallel_avoids (x : surface g) {r : unitInterval} (hr : 0 < r.val) :
    parallel p L arcs s T x r ∉ range (preliminary p L arcs) := by
  classical
  by_cases h : ∃ i, x ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := h
    rw [parallel_local p L arcs s T i hi]
    intro hit
    exact (T i).avoids_arc _ (Complex.ofReal_ne_zero.mpr (div_pos hr (s i).hd).ne')
      (small arcs s i r) ((preliminary_inside p L arcs i _).mp hit)
  · have off (i : Fin g) := mt (parallel_chart_iff p L arcs s T (x:=x) r i).mp
      (fun hi => h ⟨i,hi⟩)
    intro hit
    have old := (Bare.iterate_range_outside (fun j => B p L j) arcs (roundMap p L g) (List.finRange g)
      (fun j _ => block_full j p L) _ (fun i _ => off i)).mp hit
    rw [parallel_outside p L arcs s T (fun i hi => h ⟨i,core_in p L arcs s i hi⟩)] at old
    exact hr.ne' ((finite_range p L _).mp old).2

private theorem column_cont : Continuous (fun q : surface g × unitInterval => column p L q.1 q.2.val) :=
  (Rim.puncture p L).symm.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun _ => by simp)

private theorem local_cont (i : Fin g) {q : surface g × unitInterval} (hq : q.1 ∈ (A p L i).source) :
    ContinuousAt (fun v : surface g × unitInterval => localValue p L arcs s T i v.1 v.2) q := by
  have ha := ((A p L i).contMDiffOn_toFun.continuousOn.continuousAt
    ((A p L i).open_source.mem_nhds hq)).comp (continuous_fst.continuousAt (x:=q))
  have hB : Continuous (B p L i) :=
    continuousOn_univ.mp (block_full i p L ▸ (B p L i).contMDiffOn_toFun.continuousOn)
  apply hB.continuousAt.comp
  apply ha.fst.prodMk
  have hc : ContinuousAt (fun v : surface g × unitInterval => ((A p L i v.1).2,scaled arcs s i v.2)) q := by
    apply ha.snd.prodMk; dsimp [scaled]; fun_prop
  have v : ContinuousAt (T i).tube ((A p L i q.1).2,scaled arcs s i q.2) :=
    (T i).tube.contMDiffOn_toFun.continuousOn.continuousAt
      ((T i).tube.open_source.mem_nhds (scaled_in arcs s T i q.2 _))
  exact v.comp (f := fun w : surface g × unitInterval => ((A p L i w.1).2,scaled arcs s i w.2)) hc

/-- Joint continuity, including the seams of all disk annuli. -/
theorem parallel_continuous :
    Continuous (fun q : surface g × unitInterval => parallel p L arcs s T q.1 q.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases h : ∃ i, q.1 ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := h
    apply (local_cont p L arcs s T i hi).congr
    filter_upwards [((A p L i).open_source.preimage continuous_fst).mem_nhds hi] with w hw
    exact (parallel_local p L arcs s T i hw w.2).symm
  · have hc : IsClosed (⋃ i,core p L arcs s i) :=
      isClosed_iUnion_of_finite fun i => (compact_core p L arcs s i).isClosed
    have hn : q.1 ∈ (⋃ i,core p L arcs s i)ᶜ := fun hin => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hin
      exact h ⟨i,core_in p L arcs s i hi⟩
    apply (column_cont (g:=g) p L).continuousAt.congr
    filter_upwards [(hc.isOpen_compl.preimage continuous_fst).mem_nhds hn] with w hw
    exact (parallel_outside p L arcs s T (fun i hi => hw (mem_iUnion.mpr ⟨i,hi⟩)) w.2).symm

/-- The actual endpoint section of the simultaneous positive push. -/
def sectionMap : C(surface g,DiskWhiskers.Exterior p L arcs) :=
  ⟨fun x => ⟨parallel p L arcs s T x 1,parallel_avoids p L arcs s T x (by norm_num)⟩,
    ((parallel_continuous p L arcs s T).comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- A genuine embedded positive collar: two different surface points or
different radii give different ambient points. -/
theorem parallel_injective : Injective (fun q : surface g × unitInterval => parallel p L arcs s T q.1 q.2) := by
  intro x y eqn
  change parallel p L arcs s T x.1 x.2 = parallel p L arcs s T y.1 y.2 at eqn
  have charts (i : Fin g) : x.1 ∈ (A p L i).source ↔ y.1 ∈ (A p L i).source := by
    rw [← parallel_chart_iff p L arcs s T (x:=x.1) x.2 i,
      ← parallel_chart_iff p L arcs s T (x:=y.1) y.2 i,eqn]
  by_cases h : ∃ i, x.1 ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := h
    have hy := (charts i).mp hi
    rw [parallel_local p L arcs s T i hi,parallel_local p L arcs s T i hy] at eqn
    have b := (B p L i).toPartialEquiv.injOn (block_full i p L ▸ mem_univ _)
      (block_full i p L ▸ mem_univ _) eqn
    have tub := (T i).tube.toPartialEquiv.injOn (scaled_in arcs s T i x.2 _) (scaled_in arcs s T i y.2 _)
      (congrArg Prod.snd b)
    have ez := congrArg (Prod.fst : Block → Circle) b
    have eu := congrArg (Prod.fst : Slice → ℝ) tub
    have same : A p L i x.1 = A p L i y.1 := Prod.ext ez eu
    apply Prod.ext ((A p L i).toPartialEquiv.injOn hi hy same)
    apply Subtype.ext
    have he : x.2.val / (s i).d = y.2.val / (s i).d := Complex.ofReal_injective (congrArg Prod.snd tub)
    exact (div_left_inj₀ (s i).hd.ne').mp he
  · have hx (i : Fin g) : x.1 ∉ core p L arcs s i := fun hh => h ⟨i,core_in p L arcs s i hh⟩
    have hy (i : Fin g) : y.1 ∉ core p L arcs s i := fun hh => h ⟨i,(charts i).mpr (core_in p L arcs s i hh)⟩
    rw [parallel_outside p L arcs s T hx,parallel_outside p L arcs s T hy] at eqn
    have hp := (Rim.puncture p L).symm.injOn (by simp) (by simp) eqn
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))

theorem embedded_collar : Topology.IsEmbedding (fun q : surface g × unitInterval => parallel p L arcs s T q.1 q.2) :=
  ((parallel_continuous p L arcs s T).isClosedEmbedding (parallel_injective p L arcs s T)).isEmbedding

/-- On the access region, including both boundary stations of each band,
the positively pushed surface is literally straight vertical translation. -/
theorem parallel_access {x : surface g}
    (out : ∀ i : Fin g, x ∈ (A p L i).source → (s i).d ≤ |(A p L i x).2|) (r : unitInterval) :
    parallel p L arcs s T x r = liftAt p L x.val r.val := by
  classical
  by_cases e : ∃ i, x ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := e
    exact (parallel_local p L arcs s T i hi r).trans (local_tail p L arcs s T i hi r (out i hi))
  · exact parallel_outside p L arcs s T (fun i h => e ⟨i,core_in p L arcs s i h⟩) r

theorem access_clear {x : surface g}
    (out : ∀ i : Fin g, x ∈ (A p L i).source → (s i).d ≤ |(A p L i x).2|) {r : ℝ} (hr : 0 < r) :
    liftAt p L x.val r ∉ range (preliminary p L arcs) := by
  classical
  by_cases e : ∃ i, x ∈ (A p L i).source
  · obtain ⟨i,hi⟩ := e
    change column p L x r ∉ _
    rw [← real_column p L i hi r]
    intro hit
    have hd : (s i).radius < ‖(((A p L i x).2,(r:ℂ)) : Slice)‖ :=
      ((s i).hr.trans_le (out i hi)).trans_le (le_max_left _ _)
    exact ((arcs i).off_axis_iff (s i).large (s i).bounded hd).mpr
      (Complex.ofReal_ne_zero.mpr hr.ne') ((preliminary_inside p L arcs i _).mp hit)
  · intro hit
    have off (i : Fin g) := mt (block_column_mem p L (x:=x) i r).mp (fun hi => e ⟨i,hi⟩)
    have old := (Bare.iterate_range_outside (fun j => B p L j) arcs (roundMap p L g) (List.finRange g)
      (fun j _ => block_full j p L) _ (fun i _ => off i)).mp hit
    exact hr.ne' ((finite_range p L _).mp old).2

theorem section_annulus (i : Fin g) (a : Annulus) :
    (sectionMap p L arcs s T ((diskAnnulus i p L).symm a)).val =
      block i p L (a.1,(T i).tube (a.2,((1/(s i).d:ℝ):ℂ))) := by
  change parallel p L arcs s T _ 1 = _
  have h : (diskAnnulus i p L).symm a ∈ (A p L i).source := (A p L i).map_target (mem_univ a)
  refine (parallel_local p L arcs s T i h 1).trans ?_
  dsimp only [localValue]
  rw [core_parameter p L i a]
  rfl

end EmbeddedSurfaces.Geometry.Seed.DiskSection

#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSection.preliminary_annulus
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSection.parallel_zero
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSection.parallel_avoids
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSection.embedded_collar
