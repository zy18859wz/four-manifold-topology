import SurfaceConcordance.InsertBased
import SurfaceConcordance.InsertDiskGlue
import SurfaceConcordance.PrescribedClass
/-! Arbitrary sphere representatives, including continuous ones. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c) (f : C(S,X)) (b : C(T,X × I))
    (hb : b c.pole = (f P.x.1,P.x.2)) (int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (L : C(T,E)) (proj : ∀ z, p (L z) = (b z).1) (pole : L c.pole = F P.x.1)

theorem relative_of_projection {f g : C(S,X)} (A B : Track f g)
    (rel : (ContinuousMap.fst.comp A.map).HomotopicRel (ContinuousMap.fst.comp B.map)
      {u | u.2 = 0 ∨ u.2 = 1}) : RelEnds A B := by
  obtain ⟨H⟩ := rel
  have e : A.spaceHomotopy.toContinuousMap.HomotopicRel B.spaceHomotopy.toContinuousMap
      (prescribedEnds S) := by
    refine ⟨⟨⟨⟨fun z => H (z.1,z.2.2,z.2.1),H.continuous.comp
      (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))⟩,
      fun z => H.apply_zero _,fun z => H.apply_one _⟩,?_⟩⟩
    exact fun t z hz => H.eq_fst t (x:=(z.2,z.1)) hz
  exact (relEnds_recollar A (prescribedTrack A.spaceHomotopy) (fun _ => rfl)).trans
    ((prescribedTrack_relEnds _ _ e).trans
      (relEnds_recollar B (prescribedTrack B.spaceHomotopy) (fun _ => rfl)).symm)

theorem projected :
    ContinuousMap.fst.comp (P.inserted f b hb int).map =
      P.glue (f.comp ContinuousMap.fst) (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) := by
  ext z
  change (P.glue (cylinder f) b hb z).1 = _
  by_cases h : z ∈ P.j.source
  · rw [P.from_source _ _ _ h,P.from_source _ _ _ h]; rfl
  · rw [P.from_outer _ _ _ h,P.from_outer _ _ _ h]; rfl

theorem inserted_rel [T2Space T] (b' : C(T,X × I)) (hb' : b' c.pole = (f P.x.1,P.x.2))
    (int' : ∀ z, 0 < (b' z).2 ∧ (b' z).2 < 1)
    (eq : atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) =
      atPole c (ContinuousMap.fst.comp b') (congrArg Prod.fst hb')) :
    RelEnds (P.inserted f b hb int) (P.inserted f b' hb' int') := by
  apply relative_of_projection
  rw [projected,projected]
  obtain ⟨H⟩ := P.glue_rel (f.comp ContinuousMap.fst) _ _ _ _ eq
  exact ⟨⟨H.toHomotopy,fun t z hz => H.eq_fst t (x:=z)
    (Or.elim hz (P.away_zero _) (P.away_one _))⟩⟩

variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (v : E)

theorem pinch_class (γ : Path v (F P.x.1)) (sc : SmoothChart c) (fi : Function.Injective f)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (α : PiThree X (p v))
    (cls : atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) =
      moveClass (access P f p F hf v γ) α) :
    (P.inserted f b hb int).terminalLift p hp F hf = F ∧
    continuousQLift (P.inserted f b hb int) p v hp F hf fi fi sf sf = mH o p v α := by
  obtain ⟨b',hb',int',cls',ter,q⟩ := pinch_family P f p hp F hf o v γ sc fi sf α
  have rel := inserted_rel P f b hb int b' hb' int' (cls.trans cls'.symm)
  exact ⟨(rel.terminalLift_eq p hp F hf).trans ter,
    (continuousQLift_relEnds _ _ _ _ _ _ _ _ _ _ _ rel).trans q⟩

end SurfaceConcordance.Sphere
