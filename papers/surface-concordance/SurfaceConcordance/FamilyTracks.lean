import SurfaceConcordance.FamilyGlue
import SurfaceConcordance.ToggleCount

/-! The embeddings and the tracks share the same fixed family of patches.
All clocks use the same middle time. The entire ordered locus is enumerated. -/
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

theorem time_left (i : ℕ+) (t : I) (ht : (t:ℝ) ≤ 1/8) :
    collaredTime (time L R i t) = collaredTime (time L L i 0) := by
  have ht' : (7:ℝ)/8 ≤ (unitInterval.symm t : ℝ) := by rw [unitInterval.coe_symm_eq]; linarith
  by_cases a : i ∈ L <;> by_cases b : i ∈ R <;>
    simp only [time,a,b,↓reduceIte,collaredTime_initial ht,collaredTime_final ht',
      collaredTime_initial (by norm_num : ((0:I):ℝ) ≤ 1/8),
      collaredTime_final (by norm_num : (7:ℝ)/8 ≤ ((1:I):ℝ))]

theorem time_right (i : ℕ+) (t : I) (ht : (7:ℝ)/8 ≤ (t:ℝ)) :
    collaredTime (time L R i t) = collaredTime (time R R i 0) := by
  have ht' : (unitInterval.symm t : ℝ) ≤ 1/8 := by rw [unitInterval.coe_symm_eq]; linarith
  by_cases a : i ∈ L <;> by_cases b : i ∈ R <;>
    simp only [time,a,b,↓reduceIte,collaredTime_final ht,collaredTime_initial ht',
      collaredTime_initial (by norm_num : ((0:I):ℝ) ≤ 1/8),
      collaredTime_final (by norm_num : (7:ℝ)/8 ≤ ((1:I):ℝ))]

theorem pair (i : ℕ+) (hi : i ∈ L ∆ R) (x : UnitAddCircle) (z w : S × I)
    (hz : z = (B i).point x) (hw : w = (B i).point (x+half))
    (sep : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)) :
    z ≠ w ∧ (draw B L R z,z.2) = (draw B L R w,w.2) := by
  subst z w
  refine ⟨fun e => ((B i).on_pair x).1 (congrArg Prod.fst e),Prod.ext ?_ rfl⟩
  unfold Patch.point Patch.site
  rw [local_draw B sep L R i (mem_range_self _),local_draw B sep L R i (mem_range_self _),
    (time_middle L R i Patch.middle).mpr ⟨hi,rfl⟩]
  exact ((B i).on_pair x).2

include disj in
theorem pairs (fi : Function.Injective f) {z w : S × I} (ne : z ≠ w)
    (eq : (draw B L R z,z.2) = (draw B L R w,w.2)) :
    ∃ i : ↥(L ∆ R), ∃ x, z = (B i.val).point x ∧ w = (B i.val).point (x+half) := by
  obtain ⟨u,t⟩ := z
  obtain ⟨v,s⟩ := w
  have e : t = s := congrArg Prod.snd eq
  subst s
  have h : draw B L R (u,t) = draw B L R (v,t) := congrArg Prod.fst eq
  have n : u ≠ v := fun e => ne (Prod.ext e rfl)
  have hu : ∃ i, u ∈ range (B i).j := by
    by_contra no
    have nv : ¬ ∃ i, v ∈ range (B i).j := by
      rintro ⟨i,hv⟩
      exact no ⟨i,(draw_in B disj L R i u t).mp (h.symm ▸ (draw_in B disj L R i v t).mpr hv)⟩
    apply n
    apply fi
    simpa only [draw,mix,dite_eq_right no,dite_eq_right nv] using h
  obtain ⟨i,hi⟩ := hu
  have hv := (draw_in B disj L R i v t).mp (h ▸ (draw_in B disj L R i u t).mpr hi)
  rw [local_draw B disj L R i hi,local_draw B disj L R i hv] at h
  obtain ⟨x,a,b⟩ := (B i).only_pair fi u v _ n h
  have ht : time L R i t = Patch.middle := congrArg Prod.snd a
  obtain ⟨mem,rfl⟩ := (time_middle L R i t).mp ht
  rw [ht] at a b
  exact ⟨⟨i,mem⟩,x,a,b⟩

variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

def member (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) : C(S,X) :=
  ⟨fun x => draw B L L (x,0),
    (smooth B disj L L sm ef).continuous.comp (continuous_id.prodMk continuous_const)⟩

def track (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) :
    Track (member B L disj sm ef) (member B R disj sm ef) where
  map := ⟨fun z => (draw B L R z,z.2),(smooth B disj L R sm ef).continuous.prodMk continuous_snd⟩
  bottom := by
    have e : ∀ᶠ t : I in 𝓝 0, (t:ℝ) < 1/8 :=
      continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by norm_num : ((0:I):ℝ) < 1/8))
    filter_upwards [e] with t ht x
    refine Prod.ext ?_ rfl
    change draw B L R (x,t) = draw B L L (x,0)
    unfold draw mix
    split
    next h => exact (B h.choose).depends x _ _ (time_left L R h.choose t ht.le)
    · rfl
  top := by
    have e : ∀ᶠ t : I in 𝓝 1, 7/8 < (t:ℝ) :=
      continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (by norm_num : 7/8 < ((1:I):ℝ)))
    filter_upwards [e] with t ht x
    refine Prod.ext ?_ rfl
    change draw B L R (x,t) = draw B R R (x,0)
    unfold draw mix
    split
    next h => exact (B h.choose).depends x _ _ (time_right L R h.choose t ht.le)
    · rfl
  interior := fun _ _ a b => ⟨a,b⟩

def circle (i : ↥(L ∆ R)) (x : UnitAddCircle) :
    OrderedDouble (track B L R disj sm ef).map :=
  ⟨((B i.val).point x,(B i.val).point (x+half)),pair B L R i.val i.property x _ _ rfl rfl disj⟩

end SurfaceConcordance.Band.Family
