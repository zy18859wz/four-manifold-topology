import SurfaceConcordance.InsertGlue
/-! Relative smoothing of the actual pinched cylinder. The map on the
sphere core is preserved, with the prescribed lift. -/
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
variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]

theorem perturb (fi : Function.Injective f) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (ord : Ordinary b) {K : Set (S × I)} (cl : IsClosed K) (sub : K ⊆ P.j.source)
    {Q : C(S × I,E × I) → Prop} (close : ∀ᶠ R in 𝓝 (liftedMap (P.inserted f b hb int) p hp F hf), Q R) :
    ∃ B : Track f f, RelEnds (P.inserted f b hb int) B ∧ Generic B ∧
      (∀ z ∈ K, B.map z = b (P.j z)) ∧ Q (liftedMap B p hp F hf) := by
  let A := P.inserted f b hb int
  obtain ⟨O,opO,inside,small⟩ := graph_control (liftedMap A p hp F hf) (O:={R | Q R}) close
  obtain ⟨W,ow,contains,ctrl⟩ := lifted_graph_control A p hp F hf O opO inside
  obtain ⟨U,op,diag,h,hz,ho,fix⟩ := External.short_paths (Euc 4) X
  let V (w : (S × I) × X × I) := ((A.map w.1).1,w.2.1)
  have cp : Continuous V := (A.map.continuous.comp continuous_fst).fst.prodMk continuous_snd.fst
  have initial (u) (hu : u ∈ P.j.source) : A.map u = b (P.j u) :=
    P.from_source (cylinder f) b hb hu
  obtain ⟨g,eg,cg,bot,top,ing,sm,reg⟩ := External.fixed_chart_pair (m:=2) (n:=4)
    A.map f fi sf A.bottom A.top (fun u => A.interior u.1 u.2) P.j K P.sm P.si cl sub b
      ord.1 ord.2.1 ord.2.2.2.1 initial (W ∩ V ⁻¹' U) (ow.inter (op.preimage cp))
        (fun z => ⟨contains z,diag _⟩)
  let B : Track f f := ⟨g,bot,top,fun s t => ing (s,t)⟩
  let q : C(S × I,U) := ⟨fun z => ⟨V (z,B.map z),(cg z).2⟩,
    (cp.comp (continuous_id.prodMk B.map.continuous)).subtype_mk _⟩
  refine ⟨B,relEnds_of_spatial A B (h.comp (.prodMap (.id I) q)) (fun z => hz (q z))
    (fun z => ho (q z)) (fun r z e => fix (q z) r (congrArg Prod.fst e)),⟨sm,reg⟩,
    fun z h => (eg h).trans (initial _ (sub h)),small _ (ctrl B (fun z => (cg z).1))⟩

end SurfaceConcordance.Sphere
