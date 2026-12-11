import SurfaceConcordance.JetCharts
import SurfaceConcordance.JetNormal

/-! Surjectivity of the intrinsic normal map implies a nonzero determinant
in the very charts defining the signed sum. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Geometric Raised Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 900000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    {f g : C(S,X)} (A : Track f g) (h : C(S × I,ℝ))

def invPair (p : (S × I) × (S × I)) (u : PairCoord) :=
  (sourcePoint o p.1 u.1, sourcePoint o p.2 u.2)

def directPair (p z : (S × I) × (S × I)) : PairCoord :=
  (coordinatesFrom o p.1 z.1, coordinatesFrom o p.2 z.2)

theorem smooth_pair (p : (S × I) × (S × I))
    (ht : 0 < p.1.2 ∧ p.1.2 < 1) (hu : 0 < p.2.2 ∧ p.2.2 < 1) :
    ContMDiffAt 𝓘(ℝ,PairCoord) pairModel ∞ (invPair o p) (directPair o p p) :=
  ((smooth_source o p.1 ht).comp (directPair o p p) contDiffAt_fst.contMDiffAt).prodMk
    ((smooth_source o p.2 hu).comp (directPair o p p) contDiffAt_snd.contMDiffAt)

theorem smooth_direct (p : (S × I) × (S × I)) :
    ContMDiffAt pairModel 𝓘(ℝ,PairCoord) ∞ (directPair o p) p :=
  ((smooth_coords o p.1).comp p contMDiffAt_fst).prodMk_space
    ((smooth_coords o p.2).comp p contMDiffAt_snd)

theorem pair_section (p : (S × I) × (S × I)) :
    invPair o p ∘ directPair o p =ᶠ[𝓝 p] id := by
  have l : ∀ᶠ z : (S × I) × (S × I) in 𝓝 p, z.1.1 ∈ (positiveChart o p.1.1).source :=
    ((positiveChart o p.1.1).open_source.preimage continuous_fst.fst).mem_nhds
      (positiveChart_spec o _).2
  have r : ∀ᶠ z : (S × I) × (S × I) in 𝓝 p, z.2.1 ∈ (positiveChart o p.2.1).source :=
    ((positiveChart o p.2.1).open_source.preimage continuous_snd.fst).mem_nhds
      (positiveChart_spec o _).2
  filter_upwards [l,r] with z hz hw
  exact Prod.ext (sourcePoint_coordinatesFrom o p.1 z.1 hz)
    (sourcePoint_coordinatesFrom o p.2 z.2 hw)

theorem local_regular (fi : Function.Injective f) (gi : Function.Injective g)
    (sm : ContMDiff (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (r : OrderedDouble (Raised.map A.map h))
    (reg : NormalSurjective pairModel raisedTrackModel
      (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val) :
    let q := project A.map h _ (map_eq A.map h) r
    ContDiffAt ℝ ∞ (differenceAt o w A.map h q) (pairCoordinates o A.map q q) ∧
    Function.Surjective (fderiv ℝ (differenceAt o w A.map h q) (pairCoordinates o A.map q q)) := by
  have eq := ((map_eq A.map h _ _).mp r.property.2).1
  have lo := double_times A fi gi r.property.1 eq
  have hi := double_times A fi gi r.property.1.symm eq.symm
  have a := smooth_pair o r.val lo hi
  have b := smooth_target w (Raised.map A.map h r.val.1)
  have c := A.interior r.val.1.1 r.val.1.2 lo.1 lo.2
  have sj := surjective_section a (smooth_direct o r.val) rfl (pair_section o r.val)
  have sk := surjective_section b (smooth_inverse w (Raised.map A.map h r.val.1) c)
    (target_left w _) (target_right w _ c)
  exact normal_local reg r.property.2 (sm.comp contMDiff_fst).contMDiffAt
    (sm.comp contMDiff_snd).contMDiffAt a (pair_section o r.val).self_of_nhds b sj sk

theorem determinant_of_normal (fi : Function.Injective f) (gi : Function.Injective g)
    (sm : ContMDiff (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (reg : ∀ r : OrderedDouble (Raised.map A.map h), NormalSurjective pairModel raisedTrackModel
      (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val) :
    (∀ r, HeightSigns.frameVolume (doubleMatrix o w A.map h r) ≠ 0) ∧
    (∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q)) := by
  constructor
  · intro r
    obtain ⟨smooth,surj⟩ := local_regular o w A h fi gi sm r (reg r)
    let q := project A.map h _ (map_eq A.map h) r
    let D := fderiv ℝ (differenceAt o w A.map h q) (pairCoordinates o A.map q q)
    have der : HasFDerivAt (differenceAt o w A.map h q) D (pairCoordinates o A.map q q) :=
      (smooth.differentiableAt (by simp)).hasFDerivAt
    rw [HeightSigns.frameVolume_eq, doubleMatrix_eq o w A.map h r D der, det_split_iff]
    have dim : Module.finrank ℝ PairCoord = Module.finrank ℝ CommonSpace := by
      simp [PairCoord,CommonSpace,Module.finrank_prod]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=D.toLinearMap) dim).mpr surj,surj⟩
  · intro q zero
    let r : OrderedDouble (Raised.map A.map h) :=
      ⟨q.val,q.property.1,(map_eq A.map h _ _).mpr ⟨q.property.2,sub_eq_zero.mp zero⟩⟩
    exact (local_regular o w A h fi gi sm r (reg r)).1.of_le (by simp)

end SurfaceConcordance.Jet
