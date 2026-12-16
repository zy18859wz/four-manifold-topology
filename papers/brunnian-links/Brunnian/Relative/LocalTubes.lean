module

public import Brunnian.Relative.Positive
public import Brunnian.Relative.Calculus
public import Mathlib.Order.Filter.Bases.Finite

/-!
# Arbitrarily small tubes for the standard disk system

Move the first two sphere coordinates freely near (t,0) and
rescale the hemisphere in the remaining three coordinates.
The second disk parameter is the stereographic coordinate of
that hemisphere. The first disk parameter is normal.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo Topology
open scoped ContDiff

theorem compact_block : IsCompact block := by
  have hc : IsClosed block := (closed_plane 4).inter
    ((isClosed_le (continuous_sum 0 2) continuous_const).inter
      (isClosed_le (continuous_sum 2 4) continuous_const))
  apply (isCompact_Icc (a := fun _ : Fin 10 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset hc
  intro x hx
  have b (i : Fin 10) : (x i)^2 ≤ 1 := by
    have h1 := hx.2.1
    have h2 := hx.2.2
    rw [squareSum02] at h1
    have e : squareSum 2 4 x = x 2 ^ 2 + x 3 ^ 2 := by norm_num [squareSum, Fin.sum_univ_succ]
    rw [e] at h2
    by_cases h : 4 ≤ i.val
    · simp [hx.1 i h]
    have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h' with rfl | rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  exact ⟨fun i => by nlinarith [b i], fun i => by nlinarith [b i]⟩

variable {ι : Type} {L : ι → Region}

/-- A separate product tube for each component in any prescribed
open neighborhood. Disjointness is obtained later by normality. -/
def LocalTubes (L : ι → Region) : Prop :=
  ∀ i, ∀ W : Region, IsOpen W → L i ⊆ W →
    ∃ u, IsEmb u block plus ∧ u '' core = L i ∧
      (∀ x ∈ block, u x ∈ equator ↔ squareSum 2 4 x = 1) ∧ MapsTo u block W

/-- The part of the complement-model statement used below. -/
def TubedComplementModels : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region}, PositiveDisks L → LocalTubes L →
    ∃ (X : Four) (E : Body 3), X.pts = plus \ ⋃ i, L i ∧
      E.pts = equator \ ⋃ i, L i ∧ bd4 X.pts = E.pts

theorem ComplementModels.tubed (h : ComplementModels) : TubedComplementModels :=
  fun k _ => h k

theorem LocalTubes.neighborhoods [Finite ι] (q : LocalTubes L) (h : PositiveDisks L)
    (C : Region) (hc : IsClosed C) (hd : Disjoint C (⋃ i, L i)) :
    ∃ u, DiskTubes L u ∧ Disjoint C (⋃ i, u i '' block) := by
  have d : (univ : Set ι).PairwiseDisjoint (fun i => 𝓝ˢ (L i)) :=
    fun i _ j _ g => disjoint_nhdsSet_nhdsSet (h.compact i).isClosed (h.compact j).isClosed
      (h.disjoint g)
  obtain ⟨W,o,a⟩ := d.exists_mem_filter_basis (finite_univ : (univ : Set ι).Finite)
    (fun i => hasBasis_nhdsSet (L i))
  choose u e b r m using fun i => q i (W i \ C) ((o i).1.sdiff hc)
    (fun x hx => ⟨(o i).2 hx,disjoint_left.mp hd.symm (mem_iUnion.mpr ⟨i,hx⟩)⟩)
  refine ⟨u,⟨e,fun i j g => (a (mem_univ i) (mem_univ j) g).mono
    ((m i).image_subset.trans sdiff_subset) ((m j).image_subset.trans sdiff_subset),r,b⟩,
    disjoint_left.mpr ?_⟩
  intro x hx p
  obtain ⟨i,hi⟩ := mem_iUnion.mp p
  exact ((m i).image_subset hi).2 hx

namespace SliceTube

variable {z : V} {t a : ℝ}

def gap (t a : ℝ) (z : V) := 1 - (t + a * z 0)^2 - (a * z 1)^2
def base (z : V) := squareSum 2 4 z

def coords (t a : ℝ) (z : V) : V :=
  pt (t + a * z 0) (a * z 1) (√(gap t a z) * ht (base z))
    (√(gap t a z) * amp (base z) * z 2) (√(gap t a z) * amp (base z) * z 3)

def rad (y : V) := 1 - y 0 ^ 2 - y 1 ^ 2
def denom (y : V) := √(rad y) + y 2
def inverse (t a : ℝ) (y : V) : V :=
  pt ((y 0 - t) / a) (y 1 / a) (y 3 / denom y) (y 4 / denom y) 0

theorem base_sq (z : V) : base z = z 2^2 + z 3^2 := by
  norm_num [base,squareSum, Fin.sum_univ_succ]

theorem base_nn (z : V) : 0 ≤ base z := by rw [base_sq]; positivity

theorem height (h : z ∈ block) (p : 0 < gap t a z) : coords t a z ∈ plus := by
  refine plus_iff.mpr ⟨⟨pt_plane _ _ _ _ _,?_⟩,mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (sub_nonneg.mpr h.2.2) (by linarith [base_nn z] : 0 ≤ 1 + base z))⟩
  change squareSum 0 5 (coords t a z) = 1
  rw [coords,sq5]
  calc
    _ = (t+a*z 0)^2 + (a*z 1)^2 + √(gap t a z)^2 *
        (amp (base z)^2 * base z + ht (base z)^2) := by
      rw [base_sq]
      ring
    _ = 1 := by rw [radius (base_nn z),Real.sq_sqrt p.le,gap]; ring

theorem contact (h : z ∈ block) (p : 0 < gap t a z) :
    coords t a z ∈ equator ↔ squareSum 2 4 z = 1 := by
  rw [equator_iff,and_iff_right (height h p).1]
  change √(gap t a z) * ht (base z) = 0 ↔ base z = 1
  have nz : 1 + base z ≠ 0 := by linarith [base_nn z]
  simp only [ht,mul_eq_zero,(Real.sqrt_pos.mpr p).ne',false_or,div_eq_zero_iff,nz,
    or_false,sub_eq_zero,eq_comm (a := (1 : ℝ))]

theorem denom_eq (t a : ℝ) (z : V) :
    denom (coords t a z) = √(gap t a z) * amp (base z) := by
  change √(gap t a z) + √(gap t a z) * ht (base z) = _
  rw [← amp_eq (base_nn z),mul_add,mul_one]

theorem smooth (t a : ℝ) (p : ∀ z ∈ block, 0 < gap t a z) :
    SmoothOn (coords t a) block := by
  have g : ContDiff ℝ ∞ (gap t a) := by unfold gap; fun_prop
  have s := (SmoothOn.of_contDiff g).sqrt p
  obtain ⟨u,v⟩ := smooth_rad (show ContDiff ℝ ∞ base from smooth_sum 2 4) base_nn
  exact SmoothOn.point (.of_contDiff (by fun_prop)) (.of_contDiff (by fun_prop))
    (s.mul (.of_contDiff v)) ((s.mul (.of_contDiff u)).mul (.of_contDiff (by fun_prop)))
    ((s.mul (.of_contDiff u)).mul (.of_contDiff (by fun_prop)))

theorem embed (ha : 0 < a) (p : ∀ z ∈ block, 0 < gap t a z) :
    IsEmb (coords t a) block plus := by
  refine ⟨fun _ h => height h (p _ h),smooth t a p,inverse t a,?_,?_⟩
  · intro z hz
    rw [inverse,denom_eq]
    have hp := (mul_pos (Real.sqrt_pos.mpr (p z hz)) (amp_pos (base_nn z))).ne'
    change pt ((t + a * z 0 - t) / a) (a * z 1 / a)
      (√(gap t a z) * amp (base z) * z 2 / _) (√(gap t a z) * amp (base z) * z 3 / _) 0 = z
    simp only [add_sub_cancel_left,mul_div_cancel_left₀ _ ha.ne',mul_div_cancel_left₀ _ hp]
    exact unpack4 hz.1
  · have r : ContDiff ℝ ∞ rad := by unfold rad; fun_prop
    have s : SmoothOn denom (coords t a '' block) :=
      ((SmoothOn.of_contDiff r).sqrt (by rintro _ ⟨z,hz,rfl⟩; exact p z hz)).add
        (.of_contDiff (by fun_prop))
    have b : ∀ y ∈ coords t a '' block, 0 < denom y := by
      rintro _ ⟨z,hz,rfl⟩
      rw [denom_eq]
      exact mul_pos (Real.sqrt_pos.mpr (p z hz)) (amp_pos (base_nn z))
    exact SmoothOn.point (.of_contDiff (by fun_prop)) (.of_contDiff (by fun_prop))
      ((SmoothOn.of_contDiff (by fun_prop)).div s b) ((SmoothOn.of_contDiff (by fun_prop)).div s b)
      (.const 0)

theorem center (h : |t| < 1) (a : ℝ) : coords t a '' core = front t := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have p : 0 < gap t a z := by
      simp [gap,hz.2.1,hz.2.2]
      nlinarith [sq_abs t, abs_nonneg t]
    have hp := height hz.1 p
    refine ⟨⟨hp.1,?_,?_⟩,hp⟩
    · change t + a * z 0 = t
      rw [hz.2.1,mul_zero,add_zero]
    · change a * z 1 = 0
      rw [hz.2.2,mul_zero]
  · rw [← span_front h,← small_chart.image]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let z := pt 0 0 (x 0) (x 1) 0
    have b : base z = squareSum 0 2 x := by rw [base_sq,squareSum02]; rfl
    have eq : r x = base z := by
      rw [r,sq4,b,squareSum02,hx.1 2 (by decide),hx.1 3 (by decide)]
      ring
    have hz : z ∈ core := by
      refine ⟨⟨pt_plane4 _ _ _ _,?_,b.le.trans hx.2⟩,rfl,rfl⟩
      rw [squareSum02]
      change (0:ℝ)^2 + 0^2 ≤ 1
      norm_num
    refine ⟨z,hz,?_⟩
    rw [span_on_face t (small_chart.maps hx).1]
    change pt (t + a * 0) (a * 0) (√(1 - (t + a * 0)^2 - (a * 0)^2) * ht (base z))
        (√(1 - (t + a * 0)^2 - (a * 0)^2) * amp (base z) * x 0)
        (√(1 - (t + a * 0)^2 - (a * 0)^2) * amp (base z) * x 1) =
      pt t 0 (width t * (1 * ht (r x))) (width t * (amp (r x) * x 0))
        (width t * (amp (r x) * x 1))
    simp [eq,width,mul_assoc]

theorem continuous (t : ℝ) : Continuous (fun p : ℝ × V => coords t p.1 p.2) := by
  obtain ⟨u,v⟩ := smooth_rad (show ContDiff ℝ ∞ base from smooth_sum 2 4) base_nn
  have hc := u.continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × V → V))
  have hd := v.continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × V → V))
  simp only [Function.comp_def] at hc hd
  apply continuous_pi
  intro i
  unfold coords pt gap
  split_ifs <;> fun_prop

theorem small (h : |t| < 1) {W : Region} (hw : IsOpen W) (s : front t ⊆ W) :
    ∃ a, 0 < a ∧ (∀ z ∈ block, 0 < gap t a z) ∧ MapsTo (coords t a) block W := by
  let U := {p : ℝ × V | 0 < gap t p.1 p.2} ∩ (fun p => coords t p.1 p.2) ⁻¹' W
  have hu : IsOpen U := (isOpen_lt continuous_const
    (show Continuous (fun p : ℝ × V => gap t p.1 p.2) by unfold gap; fun_prop)).inter
    (hw.preimage (continuous t))
  have z : {(0:ℝ)} ×ˢ block ⊆ U := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change a = 0 at ha
    subst a
    have hp : 0 < gap t 0 z := by
      simp [gap]
      nlinarith [sq_abs t,abs_nonneg t]
    have b := height hz hp
    refine ⟨hp,s ⟨⟨b.1,?_,?_⟩,b⟩⟩
    · change t + 0 * z 0 = t
      rw [zero_mul,add_zero]
    · exact zero_mul _
  obtain ⟨A,B,hA,_,sA,sB,e⟩ := generalized_tube_lemma isCompact_singleton compact_block hu z
  obtain ⟨_,r,hr,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds (sA (mem_singleton _)))
  obtain ⟨a,p,q⟩ := exists_between hr.2
  have g (x : V) (hx : x ∈ block) : (a,x) ∈ U :=
    e ⟨hr' ⟨hr.1.trans p,q⟩,sB hx⟩
  exact ⟨a,p,fun x hx => (g x hx).1,fun x hx => (g x hx).2⟩

end SliceTube
theorem local_front {t : ι → ℝ} (h : ∀ i, |t i| < 1) :
    LocalTubes (fun i => front (t i)) := by
  intro i W hw sub
  obtain ⟨a,ha,p,m⟩ := SliceTube.small (h i) hw sub
  exact ⟨_,SliceTube.embed ha p,SliceTube.center (h i) a,
    fun _ hz => SliceTube.contact hz (p _ hz),m⟩

theorem PositiveDisks.local_front {t : ι → ℝ} (h : PositiveDisks (fun i => front (t i))) :
    LocalTubes (fun i => front (t i)) := by
  apply Brunnian.Relative.local_front
  intro i
  let d := (h.chart i).some
  let n := pt 0 0 1 0 0
  have hn : n ∈ curved := by
    refine ⟨⟨?_,?_⟩,zero_le_one⟩
    · intro i hi
      unfold n pt
      split_ifs <;> first | rfl | omega
    · change squareSum 0 3 n = 1
      rw [sq3]
      norm_num [n,pt]
  have k : d.map n ∈ front (t i) := d.diff.maps hn
  have b : d.map n 2 ≠ 0 := fun e =>
    one_ne_zero ((d.proper n hn).mp (equator_iff.mpr ⟨k.1.1,e⟩))
  have eq := Round.sum k.1.1
  rw [Round.u,Round.v,squareSum02,squareSum25,k.1.2.1] at eq
  nlinarith [sq_abs (t i),sq_pos_of_ne_zero b,sq_nonneg (d.map n 1),
    sq_nonneg (d.map n 3),sq_nonneg (d.map n 4)]

end Brunnian.Relative
