import SurfaceConcordance.JetApproximation
import SurfaceConcordance.JetImmersion
import SurfaceConcordance.JetCoordinates

/-! Simultaneous choice of the perturbed prescribed homotopy and an
arbitrarily small real height, both unchanged on product collars. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Jet Raised Manifold Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 850000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (H : f.Homotopy g)

include ef eg in
/-- The graph of the family stays level. Its spatial and height coordinates
are simultaneously perturbed. The raised map is transverse off its diagonal
and its actual oriented six-column matrix has nonzero determinant there. -/
theorem exists_generic_height_in (V : Set ℝ) (opV : IsOpen V) (zero : 0 ∈ V) :
    ∃ A : Track f g, RelEnds (prescribedTrack H) A ∧ Generic A ∧
      (∀ z, (A.map z).2 = z.2) ∧
      (∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r) ∧
      ∃ h : C(S × I,ℝ), (∀ z, h z ∈ V) ∧ ContMDiff (cyl 2) 𝓘(ℝ) ∞ h ∧
        (∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0) ∧ (∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0) ∧
        IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h) ∧
        (∀ r : OrderedDouble (Raised.map A.map h), NormalSurjective pairModel raisedTrackModel
          (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val) ∧
        (∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0) ∧
        (∀ q, delta A.map h q = 0 →
          ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q)) := by
  let P := prescribedTrack H
  obtain ⟨U,op,diag,path,hz,ho,fix⟩ := External.short_paths (Euc 4) X
  let L (z : (S × I) × X × ℝ) := ((P.map z.1).1,z.2.1)
  have cl : Continuous L := (P.map.continuous.comp continuous_fst).fst.prodMk continuous_snd.fst
  let Ω := (L ⁻¹' U) ∩ ((fun z : (S × I) × X × ℝ => z.2.2) ⁻¹' V)
  have openΩ : IsOpen Ω := (op.preimage cl).inter (opV.preimage continuous_snd.snd)
  obtain ⟨b,C,sb,lo,hi,eq,fixed,ctrl,pr,full⟩ :=
    Jet.perturb_pair ef eg P Ω openΩ (fun z => ⟨diag _,zero⟩)
  have bottom : ∀ᶠ t in 𝓝 (0:I), ∀ x, b (x,t) = (f x,0) := by
    filter_upwards [lo,P.bottom] with t ht hp x
    rw [eq _ ht,hp x]
  have top : ∀ᶠ t in 𝓝 (1:I), ∀ x, b (x,t) = (g x,0) := by
    filter_upwards [hi,P.top] with t ht hp x
    rw [eq _ ht,hp x]
  let A : Track f g :=
    { map := ⟨Jet.graph (Prod.fst ∘ b), b.continuous.fst.prodMk continuous_snd⟩
      bottom := by
        filter_upwards [bottom] with t ht x
        have e := congrArg Prod.fst (ht x)
        exact Prod.ext e rfl
      top := by
        filter_upwards [top] with t ht x
        have e := congrArg Prod.fst (ht x)
        exact Prod.ext e rfl
      interior := fun _ _ l u => ⟨l,u⟩ }
  let h : C(S × I,ℝ) := ⟨fun z => (b z).2,b.continuous.snd⟩
  let s : C(S × I,U) := ⟨fun z => ⟨L (z,b z),(ctrl z).1⟩,
    (cl.comp (continuous_id.prodMk b.continuous)).subtype_mk _⟩
  have rel := relEnds_of_spatial P A (path.comp (.prodMap (.id I) s))
    (fun z => hz (s z)) (fun z => ho (s z))
    (fun r z e => fix (s z) r (congrArg Prod.fst e))
  have gen : Generic A :=
    ⟨sb.fst.prodMk contMDiff_snd, fun q => pr.2.1 _ _
      (coincidence_free fixed q.property.1 q.property.2) q.property.1 q.property.2⟩
  have im : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h) :=
    Jet.immersion sb fixed full (mem_of_mem_nhds lo) (mem_of_mem_nhds hi)
      (bottom.mono fun _ ht x => (ht x).trans (bottom.self_of_nhds x).symm)
      (top.mono fun _ ht x => (ht x).trans (top.self_of_nhds x).symm)
  have reg (r : OrderedDouble (Raised.map A.map h)) :
      NormalSurjective pairModel raisedTrackModel
        (Raised.map A.map h ∘ Prod.fst) (Raised.map A.map h ∘ Prod.snd) r.val :=
    full.2.1 _ _ (coincidence_free fixed r.property.1
      (((map_eq A.map h _ _).mp r.property.2).1)) r.property.1 r.property.2
  refine ⟨A, rel, gen, fun _ => rfl, Jet.no_triple pr fixed, h, fun z => (ctrl z).2,
    sb.snd, ?_, ?_, im, reg, determinant_of_normal o w A h ef.isEmbedding.injective
      eg.isEmbedding.injective (sb.prodMk contMDiff_snd) reg⟩
  · filter_upwards [bottom] with t ht x using congrArg Prod.snd (ht x)
  · filter_upwards [top] with t ht x using congrArg Prod.snd (ht x)

include ef eg in
/-- The choice in the injectivity interval of the covering ℝ → ℝ/ℤ. -/
theorem exists_generic_height :
    ∃ A : Track f g, RelEnds (prescribedTrack H) A ∧ Generic A ∧
      (∀ z, (A.map z).2 = z.2) ∧
      (∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r) ∧
      ∃ h : C(S × I,ℝ), Raised.Small h ∧ ContMDiff (cyl 2) 𝓘(ℝ) ∞ h ∧
        (∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0) ∧ (∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0) ∧
        IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h) ∧
        (∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0) ∧
        (∀ q, delta A.map h q = 0 →
          ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q)) := by
  obtain ⟨A,rel,gen,lev,tr,h,s,sh,lo,hi,im,_,det,sm⟩ :=
    exists_generic_height_in o w ef eg H (Ioo (-(1:ℝ)/2) (1/2)) isOpen_Ioo (by
      constructor <;> norm_num)
  exact ⟨A,rel,gen,lev,tr,h,s,sh,lo,hi,im,det,sm⟩

end SurfaceConcordance.Geometric
