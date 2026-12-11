import SurfaceConcordance.BandSixSpatial
import SurfaceConcordance.GluePositive

/-! One countable family with its common fixed disk, prescribed
coordinates, preferred lifts and regular tracks inside a fixed proper arc. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
open Family CircleCount Sum.Glue

theorem short_arc :
    IsOpen short ∧ (0 : Ang) ∈ short ∧ half ∉ short ∧ InjOn angle (Ioo (-1/4:ℝ) (1/4)) := by
  have within {r : ℝ} (hr : r ∈ Ioo (-1/4:ℝ) (1/4)) :
      r ∈ Ico (-1/4:ℝ) (-1/4+1) := ⟨hr.1.le,by linarith [hr.2]⟩
  refine ⟨(AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap _ isOpen_Ioo,
    ⟨0,by norm_num,AddCircle.coe_zero _⟩,?_,?_⟩
  · rintro ⟨r,hr,e⟩
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (within hr)
      (by norm_num : (1/2:ℝ) ∈ Ico (-1/4:ℝ) (-1/4+1))).mp e
    linarith [hr.2]
  · intro t ht u hu eq
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (within ht) (within hu)).mp eq

section
open Metric
variable {S : Type} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- In any prescribed open set around the basepoint, choose a parametrized
closed unit disk. Its chart extension is nonsingular also at the rim. -/
theorem disk_in_open (s : S) {U : Set S} (op : IsOpen U) (hs : s ∈ U) :
    ∃ d : C(UnitDisk 2,S), IsClosedEmbedding d ∧ DiskSmooth (𝓡 2) d ∧
      d (origin 2) = s ∧ range d ⊆ U := by
  let c := chartAt (Euc 2) s
  have source : s ∈ c.source := mem_chart_source _ _
  have cm : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  have ht := c.map_source source
  have hU := (c.symm.continuousAt ht).preimage_mem_nhds
    (op.mem_nhds (show c.symm (c s) ∈ U by rwa [c.left_inv source]))
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds ht) hU)
  let g (y : Euc 2) := c s + r • y
  have sm : ContMDiff (𝓡 2) (𝓡 2) ∞ g := by
    apply ContDiff.contMDiff
    unfold g
    fun_prop
  have hit (y : UnitDisk 2) : g y.val ∈ c.target ∧ c.symm (g y.val) ∈ U := by
    apply sub
    have hle : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
    rw [mem_closedBall,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hle
  have smooth (z) (hz : g z ∈ c.target) :
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (c.symm ∘ g) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas cm hz).comp z (sm z)
  let d : C(UnitDisk 2,S) := ⟨fun y => c.symm (g y.val),continuous_iff_continuousAt.mpr
    fun y => (smooth y.val (hit y).1).continuousAt.comp continuous_subtype_val.continuousAt⟩
  refine ⟨d,d.continuous.isClosedEmbedding ?_,?_,?_,?_⟩
  · intro y z hy
    have eq : g y.val = g z.val := c.symm.injOn (hit _).1 (hit _).1 hy
    exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel eq))
  · intro y
    have hm : c.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas cm).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas cm).mdifferentiableOn (by simp)⟩
    refine ⟨BoundarylessManifold.isInteriorPoint,c.symm ∘ g,?_,?_,Eventually.of_forall fun _ => rfl⟩
    · filter_upwards [sm.continuous.continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds (hit y).1)] with z hz using smooth z hz
    rw [mfderiv_comp y.val ((contMDiffAt_symm_of_mem_maximalAtlas cm
      (hit y).1).mdifferentiableAt (by simp)) ((sm _).mdifferentiableAt (by simp))]
    exact (hm.symm.mfderiv_bijective (hit y).1).comp (affine_bijective _ _ hr)
  · simp [d,g,origin,c.left_inv source]
  · rintro _ ⟨y,rfl⟩
    exact (hit y).2
end

variable {S N : Type} [TopologicalSpace S] [TopologicalSpace N] {f : C(S,N)}

/-- Points can move only within one of the specified supports. -/
theorem draw_confined {Z : Set N} (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
    (small : ∀ n, range (B n).P ⊆ Zᶜ ×ˢ short)
    (L R : Finset ℕ+) (x : S) (r : I) :
    (draw B L R (x,r)).2 ∈ short ∧ ((draw B L R (x,r)).1 ∈ Z ↔ f x ∈ Z) := by
  by_cases h : ∃ i, x ∈ range (B i).j
  · obtain ⟨i,hi⟩ := h
    have pos := small i ((draw_in B disj L R i x r).mpr hi)
    exact ⟨pos.2,iff_of_false pos.1 (small i (inP B hi)).1⟩
  · have e : draw B L R (x,r) = zero f x := by simp only [draw,mix,dite_eq_right h]
    rw [e]
    exact ⟨short_arc.2.1,Iff.rfl⟩

variable [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S]

/-- All assertions for one fixed collection of moves. The same disk
and the same coordinates serve every pair of finite index sets. -/
def SpatialWitness (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (Z : Set N) (s : S)
    (t : ℕ → FundamentalGroup N (f s))
    (C : SubgroupCover (zero f s) (baseGroup (zero f) s))
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
    (sm : ∀ j, (B j).Smooth) (D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)) : Prop :=
  let ε := zero_embedding ef
  let i := ContinuousMap.id (N × Ang)
  let a := Path.refl (zero f s)
  (∀ n, s ∉ (B n).active) ∧
  (∀ n, range (B n).P ⊆ Zᶜ ×ˢ short) ∧
  (∀ n, (D n).val = label _ (up f s (t (idx n)))) ∧
  (∀ n, ∃ (e : C(N × ℝ,N × Ang)) (b' : Cylinder → N) (O : Set (N × Ang)),
    Adapted (B n) e b' O ∧ IsCore e b' i (zero f) s a (up f s (t (idx n)))) ∧
  member B ∅ disj sm ε = zero f ∧
  (∀ L, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (member B L disj sm ε)) ∧
  (∀ L x, (member B L disj sm ε x).2 ∈ short ∧
    ((member B L disj sm ε x).1 ∈ Z ↔ f x ∈ Z)) ∧
  (∃ d : C(UnitDisk 2,S), IsClosedEmbedding d ∧ DiskSmooth (𝓡 2) d ∧
    d (origin 2) = s ∧ range d ⊆ f ⁻¹' interior Z ∧
    (∀ L x, member B L disj sm ε (d x) = zero f (d x)) ∧
    ∀ L R x r, (track B L R disj sm ε).map (d x,r) = (zero f (d x),r)) ∧
  (∀ L R z, ((track B L R disj sm ε).map z).1.2 ∈ short ∧
    (((track B L R disj sm ε).map z).1.1 ∈ Z ↔ f z.1 ∈ Z)) ∧
  ∀ L R : Finset ℕ+,
    Generic (track B L R disj sm ε) ∧
    (∀ z, ((track B L R disj sm ε).map z).2 = z.2) ∧
    (∀ r, IsImmersion (𝓡 2) (𝓡 4) ∞
      (fun x => ((track B L R disj sm ε).map (x,r)).1)) ∧
    (∀ x, f x ∈ Z → ∀ r, (track B L R disj sm ε).map (x,r) = (zero f x,r)) ∧
    (∀ k : ConnectedComponents (UnorderedDouble (track B L R disj sm ε).map),
      Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k)) ∧
    totalCrossings (track B L R disj sm ε) = ((L ∆ R).card : ℕ∞) ∧
    ((track B L R disj sm ε).intoAmbient i).terminalLift C.projection C.covering
      (preferred B disj sm ε i s a C L) (preferred_projects B disj sm ε i s a C L) =
      preferred B disj sm ε i s a C R ∧
    vector B disj L R sm ε i Function.injective_id s a C =
      ∑ n ∈ L ∆ R, Finsupp.single (D n) 1

def SpatialFamilyAt (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (Z : Set N) (s : S)
    (t : ℕ → FundamentalGroup N (f s)) : Prop :=
  ∃ (C : SubgroupCover (zero f s) (baseGroup (zero f) s))
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
    (sm : ∀ j, (B j).Smooth)
    (D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)),
    SpatialWitness ef Z s t C B disj sm D

def SpatialFamily (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (Z : Set N) (s : S) : Prop :=
  ∃ t : ℕ → FundamentalGroup N (f s), SpatialFamilyAt ef Z s t

variable [ConnectedSpace N]
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (o : OrientedAtlas 3 N)
    (Z : Set N) (hz : IsClosed Z) (s : S) (base : f s ∈ interior Z)
    (b : ℕ → Cylinder → N) (bands : ∀ n, NeatBand (b n) (range f))
    (away : ∀ n, Disjoint (b n '' strip) Z)
    (same : ∀ n, b n '' strip ∩ range f = b 0 '' strip ∩ range f)
    (t : ℕ → FundamentalGroup N (f s)) (core : ∀ n, basedCore (b n) f s (t n))
    (nontriv : ∀ n, t n ∉ baseGroup f s)
    (distinct : Function.Injective fun n => label (baseGroup f s) (t n))

include o hz base bands away same core nontriv distinct in
theorem seven_family_at : SpatialFamilyAt ef Z s t := by
  obtain ⟨C⟩ := cover_exists (f:=f) s
  obtain ⟨B,disj,sm,D,small,labels,adapt,empty,emb,pairs⟩ :=
    spatial_family ef o Z hz s (interior_subset base) b bands away same t core nontriv distinct C
  obtain ⟨d,ed,sd,d0,sub⟩ := disk_in_open s (isOpen_interior.preimage f.continuous)
    (show s ∈ f ⁻¹' interior Z from base)
  have diskZ (x) : f (d x) ∈ Z := interior_subset (sub (mem_range_self x))
  have stationaryDisk (L R : Finset ℕ+) (x : UnitDisk 2) (r : I) :=
    (pairs L R).2.2.2.1 (d x) (diskZ x) r
  refine ⟨C,B,disj,sm,D,?_,small,labels,adapt,empty,emb,
    fun L x => draw_confined B disj small L L x 0,
    ⟨d,ed,sd,d0,sub,fun L x => congrArg Prod.fst (stationaryDisk L L x 0),stationaryDisk⟩,
    fun L R z => draw_confined B disj small L R z.1 z.2,pairs⟩
  rintro n ⟨y,_,e⟩
  have hs : s ∈ range (B n).j := ⟨y,e⟩
  exact (small n (inP B hs)).1 (interior_subset base)

include o hz base bands away same t core nontriv distinct in
theorem seven_family : SpatialFamily ef Z s :=
  ⟨t,seven_family_at ef o Z hz s base b bands away same t core nontriv distinct⟩

end SurfaceConcordance.GraphBuild.Separation
