import SurfaceConcordance.MoveRealize
import SurfaceConcordance.ImageCircles

/-! The collar criterion and the count over all sheet-exchanging
circle components, including those with identity label. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

open CircleCount

theorem total_of_ordered {g : C(S,X)} (A : Track f g)
    (h : ∃ u : UnitAddCircle ≃ₜ OrderedDouble A.map, ∀ θ, u (θ+half) = (u θ).swap) :
    totalCrossings A = 1 := by
  obtain ⟨u,swap⟩ := h
  let v := Patch.unorderedOf u swap
  letI : PathConnectedSpace (OrderedDouble A.map) := u.pathConnectedSpace
  letI : PathConnectedSpace (UnorderedDouble A.map) := v.symm.pathConnectedSpace
  let k := ConnectedComponents.mk (v.symm 0)
  have all : componentSet k = univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  have over : orderedOver k = univ := by simp [orderedOver,all]
  let w : AllCrossed A.map := ⟨k,⟨(Homeomorph.setCongr all).trans
    ((Homeomorph.Set.univ _).trans v)⟩,over ▸ isConnected_univ⟩
  exact ENat.card_eq_one_iff_unique.mpr
    ⟨⟨⟨w⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩⟩

theorem Patch.total (B : Patch f) (c : Continuous B.move) [T2Space S]
    (fi : Function.Injective f) : totalCrossings (B.track c) = 1 :=
  total_of_ordered _ ⟨B.ordered c fi,B.swap c fi⟩

variable {M : Type*} [TopologicalSpace M] {e : C(M × ℝ,X)} {b : Cylinder → M}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]

/-- Condition 3 of Lemma 4.1 provides collar parametrizations in the
central slice of M that are immersed and whose images lie in the surface.
Only their local images near the common boundary are required. -/
def MiddleCollar (e : C(M × ℝ,X)) (f : C(S,X)) (b : Cylinder → M) : Prop :=
  ∀ y ∈ f ⁻¹' locus e b, ∃ P : Plane → X,
    ContMDiff 𝓘(ℝ,Plane) (𝓡 4) ∞ P ∧
    (∀ u, Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡 4) P u)) ∧
    f y ∈ range P ∧ range P ⊆ range f ∧ ∀ u, ∃ m, P u = e (m,0)

/-- Corestrict the given immersed collar charts to the original surface.
Every such image is open in the surface by the inverse function theorem. -/
theorem MiddleCollar.near (h : MiddleCollar e f b)
    (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) : NearMiddle e f b := by
  let T := {z : S | ∃ m, f z = e (m,0)}
  refine ⟨interior T,isOpen_interior,?_,fun _ hz => interior_subset hz⟩
  intro y hy
  obtain ⟨P,sm,rank,⟨w,hw⟩,inside,mid⟩ := h y hy
  have a (u : Plane) : P u ∈ range f := inside (mem_range_self u)
  choose j eq using a
  have hj : (f : S → X) ∘ j = P := funext eq
  have reg := External.immersion_corestriction plane_dim _ ef j (by rw [hj]; exact sm)
    (by rw [hj]; exact rank)
  have sub : range j ⊆ T := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨m,hm⟩ := mid z
    exact ⟨m,(eq z).trans hm⟩
  exact interior_maximal sub reg.openMap.isOpen_range
    ⟨w,ef.isEmbedding.injective ((eq w).trans hw)⟩

end SurfaceConcordance.Band
