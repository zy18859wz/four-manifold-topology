import SurfaceConcordance.GlueConnected
import SurfaceConcordance.GluePolar

/-! An arbitrary finite family of smooth parametrized closed disks. Smoothness
at a boundary point is extension to a smooth map with invertible differential.
The extension input is only about one manifold and its family of disks. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Metric Filter
abbrev UnitDisk (n : ℕ) := ↥(closedBall (0 : Euc n) 1)
variable {ι X : Type*} [TopologicalSpace X] {n : ℕ} {H : Type*} [TopologicalSpace H]

structure Disks (n : ℕ) (ι X : Type*) [TopologicalSpace X] where
  e : ι → C(UnitDisk n,X)
  inj : ∀ i, Function.Injective (e i)
  disj : ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y

structure Extension (D : Disks n ι X) where
  chart : ι → Euc n → X
  emb : ∀ i, IsOpenEmbedding (chart i)
  disj : ∀ i j, i ≠ j → ∀ x y, chart i x ≠ chart j y
  agrees : ∀ i x, chart i x.val = D.e i x

def DiskSmooth (J : ModelWithCorners ℝ (Euc n) H) [ChartedSpace H X] (e : C(UnitDisk n,X)) :=
  ∀ x, J.IsInteriorPoint (e x) ∧ ∃ f : Euc n → X,
    (∀ᶠ y in 𝓝 x.val, ContMDiffAt (𝓡 n) J ∞ f y) ∧
    Function.Bijective (mfderiv (𝓡 n) J f x.val) ∧
    ∀ᶠ y in 𝓝 x, f y.val = e y

end SurfaceConcordance.Sum.Glue
namespace SurfaceConcordance
open Sum.Glue Geometric
open scoped Manifold ContDiff

/-- Brown, Locally Flat Imbeddings, Theorem 1 and the inverse function theorem.
The extension is topological. There is no gluing statement in this input. -/
axiom External.disk_extension {n : ℕ} (hn : 1 ≤ n) {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc n) H)
    [ChartedSpace H X] [IsManifold J ∞ X] (D : Disks n ι X)
    (smooth : ∀ i, DiskSmooth J (D.e i)) : Nonempty (Extension D)

end SurfaceConcordance
namespace SurfaceConcordance.Sum.Glue
open Set Topology Geometric Metric
open scoped Classical

variable {ι X : Type*} [TopologicalSpace X] (D : Disks 4 ι X)
namespace Disks
def remains : Set X := (⋃ i, D.e i '' {x | ‖x.val‖ < 1})ᶜ

theorem holds (i) (y : Disk) : D.e i y ∈ D.remains ↔ ‖y.val‖ = 1 := by
  have h : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
  constructor
  · intro e
    exact h.antisymm (le_of_not_gt fun lt => e (mem_iUnion.mpr ⟨i,y,lt,rfl⟩))
  intro he hu
  obtain ⟨j,v,hv,eq⟩ := mem_iUnion.mp hu
  by_cases e : j = i
  · subst j
    exact (show ‖v.val‖ < 1 from hv).ne (D.inj i eq ▸ he)
  exact D.disj _ _ e _ _ eq

def face (p : ι → Rim ≃ₜ Rim) (i : ι) (x : Rim) : D.remains :=
  ⟨D.e i (rim (p i x)),(D.holds _ _).mpr (rim_norm _)⟩
theorem face_cont (p : ι → Rim ≃ₜ Rim) (i : ι) : Continuous (D.face p i) :=
  ((D.e i).continuous.comp (rim_cont.comp (p i).continuous)).subtype_mk _

end Disks
variable {D}
namespace Extension
variable (E : Extension D)
include E in
theorem closed : IsClosed D.remains := by
  apply IsOpen.isClosed_compl
  apply isOpen_iUnion
  intro i
  rw [show D.e i '' {x | ‖x.val‖ < 1} = E.chart i '' ball 0 1 from ?_]
  · exact (E.emb i).isOpenMap _ isOpen_ball
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨y.val,by simpa only [mem_ball,dist_zero_right,mem_ofPred_eq] using h,E.agrees i y⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨⟨z,ball_subset_closedBall h⟩,by simpa only [mem_ball,dist_zero_right,mem_ofPred_eq] using h,
    (E.agrees _ _).symm⟩

variable [T2Space X]
def restore (p : ι → Rim ≃ₜ Rim) :
    Joined (D.face p) (B:=fun _ => Disk) (fun i x => rim (p i x)) X where
  base := Subtype.val
  limb := fun i => D.e i
  left := E.closed.isClosedEmbedding_subtypeVal
  right := by
    intro i
    let _ : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (D.e i).continuous.isClosedEmbedding (D.inj i)
  disj := D.disj
  seam := by
    intro i x y
    constructor
    · intro h
      have hmem : D.e i y ∈ D.remains := h ▸ x.property
      let z : Rim := ⟨y.val,mem_sphere_zero_iff_norm.mpr ((D.holds i y).mp hmem)⟩
      refine ⟨(p i).symm z,?_,?_⟩
      · apply Subtype.ext
        change D.e i (rim (p i ((p i).symm z))) = x.val
        rw [Homeomorph.apply_symm_apply]
        exact h.symm
      · rw [Homeomorph.apply_symm_apply]; rfl
    · rintro ⟨z,rfl,rfl⟩
      rfl
  covers := by
    intro x
    by_cases h : x ∈ D.remains
    · exact .inl ⟨⟨x,h⟩,rfl⟩
    have hu : x ∈ ⋃ i, D.e i '' {y | ‖y.val‖ < 1} := not_not.mp h
    obtain ⟨i,y,-,hy⟩ := mem_iUnion.mp hu
    exact .inr ⟨i,y,hy⟩

include E in
theorem connected [ConnectedSpace X] [Finite ι] : ConnectedSpace D.remains := by
  let _ := rimConnected
  let p := fun _ : ι => Homeomorph.refl Rim
  exact (E.restore p).connected_base (D.face_cont p)

end Extension
end SurfaceConcordance.Sum.Glue
