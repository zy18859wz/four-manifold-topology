import SurfaceConcordance.RegularCoincidences
import SurfaceConcordance.MarkedTracks
import SurfaceConcordance.OrderingCover

/-! Section 2 on an actual smooth surface and spatial four-manifold (take the
interior in the case with boundary). Both factors have their usual product
charts with the interval. Genericity is transversality to the target diagonal. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology
open scoped Manifold ContDiff
namespace Geometric
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev cyl (n : ℕ) := (𝓡 n).prod (𝓡∂ 1)
abbrev pairModel := (cyl 2).prod (cyl 2)
abbrev familyModel := (𝓡∂ 1).prod pairModel

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  {f g : C(S,X)} (A : Track f g)

theorem clock_zero_iff (u : S × I) : (A.map u).2 = 0 ↔ u.2 = 0 := by
  obtain ⟨z,t⟩ := u
  by_cases h : t = 0
  · subst t; simp [A.bottom.self_of_nhds z]
  by_cases k : t = 1
  · subst t; simp [A.top.self_of_nhds z]
  exact iff_of_false (ne_of_gt (A.interior z t (lt_of_le_of_ne (bot_le : (0:I) ≤ t) (Ne.symm h))
    (lt_of_le_of_ne (le_top : t ≤ (1:I)) k)).1) h

theorem clock_one_iff (u : S × I) : (A.map u).2 = 1 ↔ u.2 = 1 := by
  obtain ⟨z,t⟩ := u
  by_cases h : t = 0
  · subst t; simp [A.bottom.self_of_nhds z]
  by_cases k : t = 1
  · subst t; simp [A.top.self_of_nhds z]
  exact iff_of_false (ne_of_lt (A.interior z t (lt_of_le_of_ne (bot_le : (0:I) ≤ t) (Ne.symm h))
    (lt_of_le_of_ne (le_top : t ≤ (1:I)) k)).2) k

theorem double_times (fi : Function.Injective f) (gi : Function.Injective g)
    {u v : S × I} (ne : u ≠ v) (eq : A.map u = A.map v) : 0 < u.2 ∧ u.2 < 1 := by
  obtain ⟨x,t⟩ := u; obtain ⟨y,s⟩ := v
  have he := congrArg Prod.snd eq
  constructor
  · apply lt_of_le_of_ne (bot_le : (0:I) ≤ t)
    rintro rfl
    have h : s = 0 := (clock_zero_iff A _).mp (he.symm.trans ((clock_zero_iff A _).mpr rfl))
    subst s
    change A.map (x,0) = A.map (y,0) at eq
    rw [A.bottom.self_of_nhds x,A.bottom.self_of_nhds y] at eq
    exact ne (Prod.ext (fi (congrArg Prod.fst eq)) rfl)
  · apply lt_of_le_of_ne (le_top : t ≤ (1:I))
    rintro rfl
    have h : s = 1 := (clock_one_iff A _).mp (he.symm.trans ((clock_one_iff A _).mpr rfl))
    subst s
    change A.map (x,1) = A.map (y,1) at eq
    rw [A.top.self_of_nhds x,A.top.self_of_nhds y] at eq
    exact ne (Prod.ext (gi (congrArg Prod.fst eq)) rfl)

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
def Generic : Prop :=
  ContMDiff (cyl 2) (cyl 4) ∞ A.map ∧
    ∀ z : OrderedDouble A.map, NormalSurjective pairModel (cyl 4)
      (A.map ∘ Prod.fst) (A.map ∘ Prod.snd) z.val

theorem cylInterior {n : ℕ} {T : Type*} [TopologicalSpace T] [ChartedSpace (Euc n) T]
    (z : T × I) (ht : 0 < z.2 ∧ z.2 < 1) : (cyl n).IsInteriorPoint z := by
  change z ∈ (cyl n).interior (T × I)
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint,Icc_isInteriorPoint_interior ht⟩

theorem double_interiors (fi : Function.Injective f) (gi : Function.Injective g)
    {u v : S × I} (ne : u ≠ v) (eq : A.map u = A.map v) :
    pairModel.IsInteriorPoint (u,v) ∧ (cyl 4).IsInteriorPoint (A.map u) := by
  have h := double_times A fi gi ne eq
  constructor
  · change (u,v) ∈ pairModel.interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨cylInterior u h,cylInterior v (double_times A fi gi ne.symm eq.symm)⟩
  · exact cylInterior _ (A.interior u.1 u.2 h.1 h.2)

theorem dimension : Module.finrank ℝ ((Euc 2 × Euc 1) × (Euc 2 × Euc 1)) =
    Module.finrank ℝ (Euc 4 × Euc 1) + 1 := by simp [Module.finrank_prod,Euc]

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
theorem ordered_charts [T2Space S] (fi : Function.Injective f) (gi : Function.Injective g)
    (reg : Generic A) : Nonempty (ChartedSpace ℝ (OrderedDouble A.map)) := by
  let U := {z : (S × I) × (S × I) | z.1 ≠ z.2}
  have hu : IsOpen U := isOpen_ne_fun continuous_fst continuous_snd
  let Z := Coincidence (A.map ∘ Prod.fst) (A.map ∘ Prod.snd) U
  have chart : Nonempty (ChartedSpace ℝ Z) := External.transverse_curve pairModel (cyl 4)
    (A.map ∘ Prod.fst) (A.map ∘ Prod.snd) U hu (reg.1.comp contMDiff_fst)
    (reg.1.comp contMDiff_snd) dimension fun z ne eq =>
      ⟨(double_interiors A fi gi ne eq).1,(double_interiors A fi gi ne eq).2,reg.2 ⟨z,ne,eq⟩⟩
  letI := chart.some
  let e : Z ≃ₜ OrderedDouble A.map :=
    (Homeomorph.refl _).subtype (fun _ => and_comm)
  exact ⟨e.chartedSpace⟩

theorem different_charts {E : Type*} [TopologicalSpace E] [T2Space E] (L : C(S × I,E))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A) :
    Nonempty (ChartedSpace ℝ (SpatialCount.Different A.map L)) := by
  let U := {z : (S × I) × (S × I) | L z.1 ≠ L z.2}
  exact External.transverse_curve pairModel (cyl 4) (A.map ∘ Prod.fst) (A.map ∘ Prod.snd) U
    (isOpen_ne_fun (L.continuous.comp continuous_fst) (L.continuous.comp continuous_snd))
    (reg.1.comp contMDiff_fst) (reg.1.comp contMDiff_snd) dimension fun z ne eq => by
      have n : z.1 ≠ z.2 := fun h => ne (congrArg L h)
      exact ⟨(double_interiors A fi gi n eq).1,(double_interiors A fi gi n eq).2,reg.2 ⟨z,n,eq⟩⟩

end Geometric
end SurfaceConcordance
