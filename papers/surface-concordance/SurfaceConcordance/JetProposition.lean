import SurfaceConcordance.JetHeight
import SurfaceConcordance.OrientedTransverse

/-! Proposition 3.2 with intrinsic transversality, and the resulting
existence statement for the prescribed continuous homotopy. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology Raised
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)

/-- The signed height identity for every generic track and every small
self-transverse immersed raise. We sum over unordered pairs. In the absence
of triple points these are exactly the geometric double points. -/
theorem proposition_3_2 (A : Track f g) (base : S) {x : X} (b : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (h : C(S × I,ℝ)) (s : Raised.Small h)
    (imm : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ r : OrderedDouble (Raised.map A.map h), NormalSurjective pairModel
      raisedTrackModel (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base b h s = SignedTarget.iota _ (q A base b fi gi reg) := by
  obtain ⟨det,smooth⟩ := Jet.determinant_of_normal o w A h fi gi imm.contMDiff transverse
  exact height_preferred o w A base b fi gi reg h s imm det smooth

/-- For each prescribed continuous homotopy, its obstruction is realized
by the signed sum of a smooth raise with height in any given open
neighbourhood of zero. The projected track remains level, has no triple
points and lies in the given relative class. -/
theorem prescribed_height_identity
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (H : f.Homotopy g) (base : S) {x : X} (b : Path x (f base))
    (V : Set ℝ) (opV : IsOpen V) (zero : 0 ∈ V) :
    ∃ A : Track f g, RelEnds (prescribedTrack H) A ∧ Generic A ∧
      (∀ z, (A.map z).2 = z.2) ∧
      (∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r) ∧
      ∃ h : C(S × I,ℝ), (∀ z, h z ∈ V) ∧ ContMDiff (cyl 2) 𝓘(ℝ) ∞ h ∧
        (∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0) ∧ (∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0) ∧
        IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h) ∧
        (∀ r : OrderedDouble (Raised.map A.map h), NormalSurjective pairModel raisedTrackModel
          (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val) ∧
        ∃ (s : Raised.Small h) (fin : Finite (UnorderedDouble (Raised.map A.map h))),
          letI := fin
          preferredCircleSum o w A base b h s = SignedTarget.iota _
            (continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
              ef.contMDiff eg.contMDiff base b) := by
  obtain ⟨A,rel,reg,level,tr,h,bound,sm,lo,hi,im,transverse,_,_⟩ :=
    exists_generic_height_in o w ef eg H (V ∩ Ioo (-(1:ℝ)/2) (1/2)) (opV.inter isOpen_Ioo)
      ⟨zero,by constructor <;> norm_num⟩
  have s : Raised.Small h := fun z => (bound z).2
  obtain ⟨fin,sign⟩ := proposition_3_2 o w A base b ef.isEmbedding.injective
    eg.isEmbedding.injective reg h s im transverse
  refine ⟨A,rel,reg,level,tr,h,fun z => (bound z).1,sm,lo,hi,im,transverse,s,fin,?_⟩
  rw [continuousQ_relEnds _ _ _ _ _ base b _ rel, continuousQ_of_generic _ _ _ _ _ base b reg]
  exact sign

end SurfaceConcordance.Geometric
