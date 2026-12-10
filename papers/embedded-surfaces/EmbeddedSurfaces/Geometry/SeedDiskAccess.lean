import EmbeddedSurfaces.Geometry.SeedDiskCrossing
import EmbeddedSurfaces.Geometry.SeedRimBlock

/-! Access paths outside arbitrary prescribed finite bands in the actual
preliminary surgery annuli. Clamp the signed annular coordinate on each side
of its deleted central circle. All changes have compact support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology Filter Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskAccess
open BoundaryDual
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
def annulus (i : Fin g) := (DiskChart.diskAnnulus i p L).toOpenPartialHomeomorph
local notation "A" => annulus p L

private theorem full (i : Fin g) : (A i).target = univ := rfl
theorem in_source (i : Fin g) (v : Circle × ℝ) : (A i).symm v ∈ (A i).source :=
  (A i).map_target ((full p L i) ▸ mem_univ v)
theorem read_write (i : Fin g) (v : Circle × ℝ) : A i ((A i).symm v) = v :=
  (A i).right_inv ((full p L i) ▸ mem_univ v)
theorem write_cont (i : Fin g) : Continuous (A i).symm :=
  continuousOn_univ.mp ((full p L i) ▸ (A i).continuousOn_invFun)

theorem disjoint {i j : Fin g} (h : i ≠ j) : Disjoint (A i).source (A j).source :=
  (DiskChart.disjoint_targets i p L h).preimage (roundMap p L g)

theorem clean_iff (x : surface g) : x ∈ clean g ↔
    ∀ i : Fin g, ∀ z : Circle, (A i).symm (z,0) ≠ x := by
  constructor
  · intro h i z eqn
    apply h i
    exact ⟨⟨Cycles.vector z,(Cycles.vector_sq z).le⟩,
      congrArg Subtype.val ((DiskChart.central_curve i p L z).symm.trans eqn)⟩
  · intro h i hx
    obtain ⟨w,hw⟩ := hx
    have hb := (VerticalDisk.meets_surface_iff i w).mp (hw ▸ x.property)
    let z := Cycles.circle w.val.1 w.val.2 hb
    apply h i z
    rw [show (A i).symm (z,0) = Cycles.diskCycle i z from DiskChart.central_curve i p L z]
    exact Subtype.ext hw

theorem coord_ne (x : clean g) (i : Fin g) (h : x.val ∈ (A i).source) :
    (A i x.val).2 ≠ 0 := by
  intro he
  apply (clean_iff p L x.val).mp x.property i (A i x.val).1
  have e : ((A i x.val).1, (0:ℝ)) = A i x.val := Prod.ext rfl he.symm
  exact (congrArg (A i).symm e).trans ((A i).left_inv h)

private def clamp (d t : ℝ) := if t < 0 then min t (-d) else max t d

private theorem clamp_large (d t : ℝ) (ht : d ≤ |t|) : clamp d t = t := by
  by_cases h : t < 0
  · rw [abs_of_neg h] at ht; simp [clamp,h,min_eq_left (by linarith : t ≤ -d)]
  · rw [abs_of_nonneg (le_of_not_gt h)] at ht; simp [clamp,h,max_eq_left ht]

private theorem clamp_bound (d t : ℝ) : d ≤ |clamp d t| := by
  by_cases h : t < 0
  · have hu := min_le_right t (-d)
    simp only [clamp,if_pos h]
    linarith [neg_le_abs (min t (-d))]
  · exact (le_max_right t d).trans (by simpa [clamp,h] using le_abs_self (max t d))

private theorem clamp_cont (d : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (clamp d) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · exact (continuous_id.min (continuous_const (y := -d))).continuousAt.congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with u hu; simp [clamp,hu])
  · exact (continuous_id.max (continuous_const (y := d))).continuousAt.congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h] with u hu; simp [clamp,not_lt.mpr hu.le])

def outside (d : Fin g → ℝ) : Set (surface g) :=
  {x | ∀ i : Fin g, ∀ h : x ∈ (A i).source, d i ≤ |(A i x).2|}

private def support (d : Fin g → ℝ) : Set (surface g) :=
  ⋃ i : Fin g, (A i).symm '' ((univ : Set Circle) ×ˢ Icc (-d i) (d i))

private theorem closed_support (d : Fin g → ℝ) : IsClosed (support p L d) :=
  isClosed_iUnion_of_finite fun i =>
    (((isCompact_univ.prod isCompact_Icc).image (write_cont p L i)).isClosed)

private def shift (d : Fin g → ℝ) (i : Fin g) (x : surface g) : surface g :=
  (A i).symm ((A i x).1,clamp (d i) (A i x).2)

private def clear (d : Fin g → ℝ) (x : clean g) : surface g := by
  classical exact if h : ∃ i : Fin g, x.val ∈ (A i).source then shift p L d h.choose x.val else x.val

private theorem clear_on (d : Fin g → ℝ) {x : clean g} {i : Fin g} (hx : x.val ∈ (A i).source) :
    clear p L d x = shift p L d i x.val := by
  classical
  have h : ∃ j : Fin g, x.val ∈ (A j).source := ⟨i,hx⟩
  have eqn : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (disjoint p L hn) h.choose_spec hx
  unfold clear
  rw [dif_pos h,eqn]

private theorem clear_off (d : Fin g → ℝ) {x : clean g} (hx : x.val ∉ support p L d) :
    clear p L d x = x.val := by
  classical
  by_cases h : ∃ i : Fin g, x.val ∈ (A i).source
  · obtain ⟨i,hi⟩ := h
    have hb : d i ≤ |(A i x.val).2| := by
      by_contra! hn
      exact hx (mem_iUnion.mpr ⟨i,A i x.val,⟨mem_univ _,(abs_lt.mp hn).1.le,(abs_lt.mp hn).2.le⟩,(A i).left_inv hi⟩)
    rw [clear_on p L d hi,shift,clamp_large _ _ hb]
    exact (A i).left_inv hi
  · unfold clear; rw [dif_neg h]

private theorem clear_cont (d : Fin g → ℝ) : Continuous (clear p L d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have cv : Continuous (fun y : clean g => y.val) := continuous_subtype_val
  by_cases h : ∃ i : Fin g, x.val ∈ (A i).source
  · obtain ⟨i,hi⟩ := h
    have hc : ContinuousAt (fun y : clean g => A i y.val) x :=
      ((A i).continuousAt hi).comp continuous_subtype_val.continuousAt
    have ht : ContinuousAt (fun y : clean g => clamp (d i) (A i y.val).2) x := by
      exact ContinuousAt.comp (f := fun y : clean g => (A i y.val).2)
        (clamp_cont (d i) (coord_ne p L x i hi)) hc.snd
    have hs : ContinuousAt (fun y : clean g => shift p L d i y.val) x :=
      (write_cont p L i).continuousAt.comp (hc.fst.prodMk ht)
    apply hs.congr_of_eventuallyEq
    filter_upwards [((A i).open_source.preimage cv).mem_nhds (x := x) hi] with y hy
    exact clear_on p L d hy
  · have hn : x.val ∉ support p L d := by
      rintro hs
      obtain ⟨i,v,_,hv⟩ := mem_iUnion.mp hs
      exact h ⟨i,hv ▸ in_source p L i v⟩
    apply cv.continuousAt.congr_of_eventuallyEq
    filter_upwards [((closed_support p L d).isOpen_compl.preimage cv).mem_nhds (x := x) hn] with y hy
    exact clear_off p L d hy

private theorem clear_mem (d : Fin g → ℝ) (x : clean g) : clear p L d x ∈ outside p L d := by
  intro j hj
  by_cases h : ∃ i : Fin g, x.val ∈ (A i).source
  · obtain ⟨i,hi⟩ := h
    rw [clear_on p L d hi] at hj ⊢
    have hs := in_source p L i ((A i x.val).1,clamp (d i) (A i x.val).2)
    have eqn : i = j := by by_contra hn; exact Set.disjoint_left.mp (disjoint p L hn) hs hj
    subst j
    rw [shift,read_write]
    exact clamp_bound _ _
  · classical
    unfold clear at hj
    rw [dif_neg h] at hj
    exact (h ⟨j,hj⟩).elim

def retract (d : Fin g → ℝ) : C(clean g,outside p L d) :=
  ⟨fun x => ⟨clear p L d x,clear_mem p L d x⟩,(clear_cont p L d).subtype_mk _⟩

theorem outside_clean {d : Fin g → ℝ} (hd : ∀ i, 0 < d i) {x : surface g}
    (hx : x ∈ outside p L d) : x ∈ clean g := by
  apply (clean_iff p L x).mpr
  rintro i z rfl
  have h := hx i (in_source p L i (z,0))
  rw [read_write] at h
  simpa using (lt_of_lt_of_le (hd i) h)

theorem retract_fixes {d : Fin g → ℝ} (hd : ∀ i, 0 < d i) (x : outside p L d) :
    retract p L d ⟨x.val,outside_clean p L hd x.property⟩ = x := by
  apply Subtype.ext
  change clear p L d _ = _
  by_cases h : ∃ i : Fin g, x.val ∈ (A i).source
  · obtain ⟨i,hi⟩ := h
    rw [clear_on p L d (x := ⟨x.val,outside_clean p L hd x.property⟩) hi]
    change (A i).symm ((A i x.val).1,clamp (d i) (A i x.val).2) = x.val
    rw [clamp_large _ _ (x.property i hi)]
    exact (A i).left_inv hi
  · classical unfold clear; rw [dif_neg h]

theorem outside_connected {d : Fin g → ℝ} (hd : ∀ i, 0 < d i) : PathConnectedSpace (outside p L d) := by
  letI := boundary_connected g
  have hs : Function.Surjective (retract p L d) := fun x => ⟨_,retract_fixes p L hd x⟩
  exact hs.pathConnectedSpace (retract p L d).continuous

private theorem signed_clamp {r t : ℝ} (ht : t≠0) :
    ContinuousAt (fun z : ℝ × ℝ => clamp z.1 z.2) (r,t) := by
  rcases lt_or_gt_of_ne ht with h|h
  · apply (continuous_snd.min continuous_fst.neg).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (gt_mem_nhds h)] with p hp
    change p.2<0 at hp; simp [clamp,hp]
  · apply (continuous_snd.max continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (lt_mem_nhds h)] with p hp
    change 0<p.2 at hp; simp [clamp,not_lt.mpr hp.le]

private theorem threshold_le (a : unitInterval) (r : ℝ) : a.val*r≤|r| := by
  by_cases h : 0≤r
  · rw [abs_of_nonneg h]; exact mul_le_of_le_one_left h a.property.2
  exact (mul_nonpos_of_nonneg_of_nonpos a.property.1 (le_of_not_ge h)).trans (abs_nonneg _)

private def move (d : Fin g → ℝ) (q : unitInterval × clean g) : surface g :=
  clear p L (fun i => q.1.val*d i) q.2

private theorem move_cont (d : Fin g → ℝ) : Continuous (move p L d) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,x⟩
  have cv : Continuous (fun q : unitInterval × clean g => q.2.val) := continuous_subtype_val.comp continuous_snd
  by_cases hm : ∃ i : Fin g, x.val ∈ (A i).source
  · obtain ⟨i,hi⟩ := hm
    have atX : ContinuousAt (fun q : unitInterval × clean g => A i q.2.val) (a,x) :=
      ContinuousAt.comp (f := fun q : unitInterval × clean g => q.2.val) ((A i).continuousAt hi) cv.continuousAt
    have atR : Continuous (fun q : unitInterval × clean g => q.1.val*d i) := by fun_prop
    have cc : ContinuousAt (fun q : unitInterval × clean g => clamp (q.1.val*d i) (A i q.2.val).2) (a,x) :=
      ContinuousAt.comp (g := fun z : ℝ × ℝ => clamp z.1 z.2) (f := fun q : unitInterval × clean g => (q.1.val*d i,(A i q.2.val).2))
        (signed_clamp (r:=a.val*d i) (coord_ne p L x i hi)) (atR.continuousAt.prodMk atX.snd)
    have hs : ContinuousAt (fun q : unitInterval × clean g => shift p L (fun j => q.1.val*d j) i q.2.val) (a,x) :=
      ContinuousAt.comp (f := fun q : unitInterval × clean g => ((A i q.2.val).1,clamp (q.1.val*d i) (A i q.2.val).2))
        (write_cont p L i).continuousAt (atX.fst.prodMk cc)
    apply hs.congr_of_eventuallyEq
    filter_upwards [((A i).open_source.preimage cv).mem_nhds (x := (a,x)) hi] with q hq
    exact clear_on p L _ hq
  · let m (i : Fin g) := |d i|
    have hn : x.val ∉ support p L m := by
      rintro h; obtain ⟨i,v,_,e⟩ := mem_iUnion.mp h
      exact hm ⟨i,e ▸ in_source p L i v⟩
    apply cv.continuousAt.congr_of_eventuallyEq
    filter_upwards [((closed_support p L m).isOpen_compl.preimage cv).mem_nhds (x := (a,x)) hn] with q hq
    apply clear_off
    rintro h; obtain ⟨i,v,hv,e⟩ := mem_iUnion.mp h
    exact hq (mem_iUnion.mpr ⟨i,v,⟨hv.1,⟨by linarith [hv.2.1,threshold_le q.1 (d i)],hv.2.2.trans (threshold_le q.1 (d i))⟩⟩,e⟩)

open OAI.AlgebraicTopology.VanKampen in
/-- Slide the two sides of every deleted annulus core away from the core.
The threshold grows continuously from zero to its final value. -/
def clearHomotopy (d : Fin g → ℝ) :
    (into (clean g)).Homotopy ((into (outside p L d)).comp (retract p L d)) where
  toFun := move p L d
  continuous_toFun := move_cont p L d
  map_zero_left x := by
    change clear p L (fun i => (0:ℝ)*d i) x=x.val
    by_cases h : ∃ i : Fin g, x.val ∈ (A i).source
    · obtain ⟨i,hi⟩ := h; rw [clear_on p L _ hi,shift,zero_mul,clamp_large 0 _ (abs_nonneg _)]
      exact (A i).left_inv hi
    · classical unfold clear; rw [dif_neg h]
  map_one_left x := by
    change clear p L (fun i => (1:ℝ)*d i) x=clear p L d x
    simp

end EmbeddedSurfaces.Geometry.Seed.DiskAccess
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskAccess.clearHomotopy
