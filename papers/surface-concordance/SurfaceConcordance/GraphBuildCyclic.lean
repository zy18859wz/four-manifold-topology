import SurfaceConcordance.GraphBuildProduct

/-! The connecting annuli of Section 5.3. The collar coordinate y is
rescaled to the unit interval. All initial levels are on the first
open half of the doubled interval circle. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open scoped ContDiff
set_option maxHeartbeats 700000

def beta (y : ℝ) := Band.cutoff (3*(1-y))
theorem beta_smooth : ContDiff ℝ ∞ beta := Band.cutoff_smooth.comp (by fun_prop)
theorem beta_range (y : ℝ) : beta y ∈ Icc 0 1 := Band.cutoff_range _
theorem beta_low {y : ℝ} (hy : y ≤ 1/3) : beta y = 0 :=
  Band.cutoff_supported (le_trans (by linarith : (2:ℝ) ≤ 3*(1-y)) (le_abs_self _))
theorem beta_high {y : ℝ} (hy : y ∈ Icc (2/3:ℝ) 1) : beta y = 1 :=
  Band.cutoff_flat _ (by constructor <;> linarith [hy.1,hy.2])

def level (d i : ℕ) : ℝ := ((i:ℝ)+1)/(2*((d:ℝ)+1))
def next (d i : ℕ) : ℝ := if i+1 < d then level d (i+1) else level d 0+1
def realLift (d i : ℕ) (y : ℝ) :=
  (1-beta y)*level d i + beta y*next d i

theorem realLift_smooth (d i) : ContDiff ℝ ∞ (realLift d i) :=
  (contDiff_const.sub beta_smooth).mul contDiff_const |>.add (beta_smooth.mul contDiff_const)

theorem level_pos (d i) : 0 < level d i := by unfold level; positivity
theorem level_lt {d i} (h : i < d) : level d i < 1/2 := by
  rw [level,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (i:ℝ) < d from by exact_mod_cast h]

theorem level_mono (d) : StrictMono (level d) := by
  intro i j h
  exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast h : (i:ℝ) < j) _) (by positivity)

theorem next_mono {d i j} (h : i < j) (hj : j < d) : next d i < next d j := by
  rw [next,if_pos (show i+1 < d by omega),next]
  split
  · exact level_mono d (by omega)
  · linarith [level_lt (show i+1 < d by omega),level_pos d 0]

theorem mix_lt {a b c e : ℝ} (h : a < b) (k : c < e) (y : ℝ) :
    (1-beta y)*a + beta y*c < (1-beta y)*b + beta y*e := by
  obtain ⟨l,u⟩ := beta_range y
  rcases l.eq_or_lt with hy|hy
  · rw [← hy]; simpa
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr u))
      (mul_lt_mul_of_pos_left k hy)

theorem ordered {d i j} (h : i < j) (hj : j < d) (y : ℝ) :
    realLift d i y < realLift d j y ∧ realLift d j y < realLift d i y + 1 := by
  refine ⟨mix_lt (level_mono d h) (next_mono h hj) y,?_⟩
  have step : next d j < next d i + 1 := by
    rw [next, next, if_pos (show i+1 < d by omega)]
    split
    · linarith [level_lt (show j+1 < d by assumption),level_pos d (i+1)]
    · linarith [level_mono d (show 0 < i+1 by omega)]
  have a : level d j < level d i + 1 := by linarith [level_lt hj,level_pos d i]
  unfold realLift
  linarith [mix_lt a step y]

def value (d i : ℕ) (y : I) : Cycle := ang (realLift d i y)

theorem distinct {d i j} (h : i < j) (hj : j < d) (y : I) : value d i y ≠ value d j y := by
  have e := ordered h hj y
  have a : realLift d i y ∈ Ico (realLift d i y) (realLift d i y + 1) :=
    ⟨le_rfl,by linarith⟩
  have b : realLift d j y ∈ Ico (realLift d i y) (realLift d i y + 1) := ⟨e.1.le,e.2⟩
  exact fun eq => e.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) a b).mp eq)

theorem value_injective (d : ℕ) (y : I) :
    Function.Injective (fun i : Fin d => value d i.val y) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (distinct h j.isLt y eq).elim
  · exact Fin.ext h
  · exact (distinct h i.isLt y eq.symm).elim

theorem lower_collar (d i) {y : I} (hy : (y:ℝ) ≤ 1/3) :
    value d i y = ang (level d i) := by simp [value,realLift,beta_low hy]

theorem upper_collar (d i) {y : I} (hy : 2/3 ≤ (y:ℝ)) :
    value d i y = ang (level d (if i+1 < d then i+1 else 0)) := by
  simp only [value,realLift,beta_high ⟨hy,y.property.2⟩,sub_self,zero_mul,one_mul,zero_add,next]
  split
  · rfl
  · change ((level d 0 + 1:ℝ):Cycle) = ((level d 0:ℝ):Cycle)
    rw [AddCircle.coe_add,show ((1:ℝ):Cycle) = 0 by simp,add_zero]

def graph (d i : ℕ) : C(Klein.Ann,Klein.Ann × Cycle) :=
  ⟨fun z => (z,value d i z.1),continuous_id.prodMk (ang.continuous.comp
    ((realLift_smooth d i).continuous.comp (continuous_subtype_val.comp continuous_fst)))⟩

theorem graph_closed (d i : ℕ) : IsClosedEmbedding (graph d i) :=
  (graph d i).continuous.isClosedEmbedding (fun _ _ h =>
    congrArg (fun z : Klein.Ann × Cycle => z.1) h)

theorem disjoint_graphs (d) :
    Pairwise (fun i j : Fin d => Disjoint (range (graph d i)) (range (graph d j))) := by
  intro i j ne
  rw [disjoint_left]
  rintro z ⟨a,rfl⟩ ⟨b,e⟩
  have r : b = a := congrArg (fun z : Klein.Ann × Cycle => z.1) e
  subst b
  exact ne ((value_injective d a.1) (congrArg (fun z : Klein.Ann × Cycle => z.2) e.symm))

def pieces (d : ℕ) : Set (Klein.Ann × Cycle) := ⋃ i : Fin d, range (graph d i)

def fiber (d : ℕ) (a : Klein.Ann) := {u : Cycle | (a,u) ∈ pieces d}

def fiberEquiv (d : ℕ) (a : Klein.Ann) : Fin d ≃ ↥(fiber d a) := by
  let f : Fin d → ↥(fiber d a) := fun i =>
    ⟨value d i a.1,mem_iUnion.mpr ⟨i,⟨a,rfl⟩⟩⟩
  refine Equiv.ofBijective f ⟨fun i j e => value_injective d a.1 (congrArg Subtype.val e),?_⟩
  rintro ⟨u,hu⟩
  obtain ⟨i,b,h⟩ := mem_iUnion.mp (show (a,u) ∈ pieces d from hu)
  have e : b = a := congrArg (fun z : Klein.Ann × Cycle => z.1) h
  subst b
  exact ⟨i,Subtype.ext (congrArg (fun z : Klein.Ann × Cycle => z.2) h)⟩

end SurfaceConcordance.GraphBuild.Cyclic
