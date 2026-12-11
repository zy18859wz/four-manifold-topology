import SurfaceConcordance.ProductStatement
import SurfaceConcordance.MappingRecovery

/-! The prescribed relative homotopy class in Theorem 1.1. The end set
is the union of the two entire copies of the surface. Collaring changes
neither this class nor its obstruction. A deformation can be transported
along any such relative homotopy with the same final smooth isotopy. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology Track
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
  (H K : f.Homotopy g)

def prescribedEnds (S : Type*) : Set (I × S) := {z | z.1 = 0 ∨ z.1 = 1}

def collaredPrescription : f.Homotopy g where
  toFun z := H (collarTime z.1,z.2)
  continuous_toFun := H.continuous.comp ((collarTime_continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left s := by rw [collarTime_zero.self_of_nhds,H.apply_zero]
  map_one_left s := by rw [collarTime_one.self_of_nhds,H.apply_one]

theorem prescribedTrack_map (s : S) (t : I) :
    (prescribedTrack H).map (s,t) = (collaredPrescription H (t,s),t) := rfl

/-- The actual spatial part of the prescribed track is obtained by a
relative homotopy of the original homotopy, holding both endpoint maps fixed. -/
def collarRelative : ContinuousMap.HomotopyRel H.toContinuousMap
    (collaredPrescription H).toContinuousMap (prescribedEnds S) where
  toFun w := H (collarBlend w.1 w.2.1,w.2.2)
  continuous_toFun := H.continuous.comp
    ((collarBlend_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  map_zero_left z := by simp [collarBlend]
  map_one_left z := by simp [collarBlend,collaredPrescription]
  prop' r := by
    rintro ⟨t,s⟩ ht
    change H (collarBlend r t,s) = H (t,s)
    rcases (show t = 0 ∨ t = 1 from ht) with rfl|rfl <;>
      simp [collarBlend,collarTime_zero.self_of_nhds,collarTime_one.self_of_nhds]

theorem prescribedTrack_relEnds
    (h : ContinuousMap.HomotopicRel H.toContinuousMap K.toContinuousMap (prescribedEnds S)) :
    RelEnds (prescribedTrack H) (prescribedTrack K) := by
  obtain ⟨P⟩ := h
  let slice (r : I) : f.Homotopy g :=
    { toFun := fun z => P (r,z)
      continuous_toFun := P.continuous.comp (continuous_const.prodMk continuous_id)
      map_zero_left := fun s => (P.eq_fst r (x:=(0,s)) (Or.inl rfl)).trans (H.apply_zero s)
      map_one_left := fun s => (P.eq_fst r (x:=(1,s)) (Or.inr rfl)).trans (H.apply_one s) }
  refine ⟨fun r => prescribedTrack (slice r),?_,?_,?_⟩
  · exact (P.continuous.comp (continuous_fst.prodMk
      ((collarTime_continuous.comp continuous_snd.snd).prodMk continuous_snd.fst))).prodMk continuous_snd.snd
  · exact congrArg prescribedTrack (DFunLike.ext _ _ (fun z => P.apply_zero z) : slice 0 = H)
  · exact congrArg prescribedTrack (DFunLike.ext _ _ (fun z => P.apply_one z) : slice 1 = K)

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]

namespace ProductDeformation

def prepend (P : ContinuousMap.HomotopyRel H.toContinuousMap K.toContinuousMap (prescribedEnds S))
    (D : ProductDeformation K) : ProductDeformation H := by
  let i : C(X,X × ℝ) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  let last : C(I × S,X × ℝ) := ⟨fun z => D.family (1,z),
    D.family.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Q : ContinuousMap.HomotopyRel (i.comp K.toContinuousMap) last (prescribedEnds S) :=
    { toContinuousMap := D.family
      map_zero_left := fun z => D.initial z.1 z.2
      map_one_left := fun _ => rfl
      prop' := by
        rintro r ⟨t,s⟩ ht
        change D.family (r,t,s) = (K (t,s),0)
        rcases (show t = 0 ∨ t = 1 from ht) with rfl|rfl
        · rw [D.atBottom,K.apply_zero]
        · rw [D.atTop,K.apply_one] }
  let R := (P.compContinuousMap i).trans Q
  refine ⟨R.toContinuousMap,fun t s => R.apply_zero (t,s),?_,?_,?_,?_⟩
  · exact fun r s => (R.eq_fst r (x:=(0,s)) (Or.inl rfl)).trans
      (congrArg (fun x => (x,(0:ℝ))) (H.apply_zero s))
  · exact fun r s => (R.eq_fst r (x:=(1,s)) (Or.inr rfl)).trans
      (congrArg (fun x => (x,(0:ℝ))) (H.apply_one s))
  · rw [show (fun z : I × S => R.toContinuousMap (1,z)) = (fun z => D.family (1,z)) from
      funext (fun z => R.apply_one z)]
    exact D.smoothFinish
  · intro t
    rw [show (fun s : S => R.toContinuousMap (1,t,s)) = (fun s => D.family (1,t,s)) from
      funext (fun s => R.apply_one (t,s))]
    exact D.embeddings t

theorem nonempty_iff
    (h : ContinuousMap.HomotopicRel H.toContinuousMap K.toContinuousMap (prescribedEnds S)) :
    Nonempty (ProductDeformation H) ↔ Nonempty (ProductDeformation K) := by
  obtain ⟨P⟩ := h
  exact ⟨Nonempty.map (prepend K H P.symm),Nonempty.map (prepend H K P)⟩
end ProductDeformation

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X]
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (base : S) {x : X} (b : Path x (f base))

theorem continuousQ_prescribed
    (h : ContinuousMap.HomotopicRel H.toContinuousMap K.toContinuousMap (prescribedEnds S)) :
    continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b =
    continuousQ (prescribedTrack K) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b :=
  continuousQ_relEnds _ _ _ _ _ base b _ (prescribedTrack_relEnds H K h)

theorem productCriterion_congr [CompactSpace X] (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X)
    (h : ContinuousMap.HomotopicRel H.toContinuousMap K.toContinuousMap (prescribedEnds S)) :
    ProductCriterion oS oX ef eg H base b ↔ ProductCriterion oS oX ef eg K base b := by
  rw [productCriterion_iff_sufficiency,productCriterion_iff_sufficiency,
      continuousQ_prescribed H K ef eg base b h,ProductDeformation.nonempty_iff H K h]
end SurfaceConcordance.Geometric
