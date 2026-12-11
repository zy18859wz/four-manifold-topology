import SurfaceConcordance.OrientedDerivative
import SurfaceConcordance.OrientedComponent

/-! Proposition 3.2. Construct the oriented traversal on each non-self-dual
component in the actual ordered double locus and use the sheet derivative
calculation. No adapted-circuit hypothesis remains. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Raised CircleCount HeightCrossings OrientedCurve
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [SecondCountableTopology S] [SecondCountableTopology X]
    [T2Space S] [T2Space X] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (base : S) {x : X} (accessPath : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)

include fi gi reg in
theorem oriented_ordered_circle (q : OrderedDouble A.map) (hc : IsCompact (connectedComponent q)) :
    ∃ l : C(I,OrderedDouble A.map), l 0 = q ∧ l 1 = q ∧ InjOn l (Iio 1) ∧
      l '' (Iio 1) = connectedComponent q ∧ ∀ t : I, 0 < t → t < 1 → GoodVelocity o w A.map l t :=
  External.oriented_coincidence_circle o w (A.map ∘ Prod.fst) (A.map ∘ Prod.snd)
    {p : Param S | p.1 ≠ p.2} (isOpen_ne_fun continuous_fst continuous_snd)
    (reg.1.comp contMDiff_fst) (reg.1.comp contMDiff_snd)
    (fun z ne e => ⟨(double_interiors A fi gi ne e).1,(double_interiors A fi gi ne e).2,
      reg.2 ⟨z,ne,e⟩⟩) q hc

variable [CompactSpace S] [ConnectedSpace X] [ConnectedSpace S]
    (h : C(S × I,ℝ)) (s : Raised.Small h)
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))

include fi gi reg transverse smooth in
theorem adapted_mixed_component (K : ConnectedComponents (UnorderedDouble A.map))
    (mixed : ∀ q ∈ orderedOver K, reverseLabel _ (preferredSpatialLabel A base accessPath q) ≠
        preferredSpatialLabel A base accessPath q) :
    AdaptedCircuit o w A.map h K := by
  let C := coverFor base accessPath
  let L := initialPathLift A base accessPath
  let lift := initialPathLift_projects A base accessPath
  have compact := compact_preimage C.projection C.point A.map L lift C.covering K mixed
  have compactK : IsCompact (componentSet K) := by
    rw [← ordered_image A.map K]
    exact compact.image OrderedDouble.isCoveringMap_forgetOrder.continuous
  let _ := (unordered_charts A fi gi reg).some
  have circle := component_circle_of_compact K compactK
  obtain ⟨r,hr,ne⟩ := traversal_away A.map h K circle
    (fun q _ => simple_of_volume o w A.map h smooth transverse q)
  have hc : IsCompact (connectedComponent (r 0)) :=
    compact.of_isClosed_subset isClosed_connectedComponent (component_subset A.map K _ (hr.over 0))
  obtain ⟨l,first,last,inj,ran,pos⟩ := oriented_ordered_circle o w A fi gi reg (r 0) hc
  let _ := chart_locallyPathConnected (M:=X) (𝓡 4)
  have hl := projected_traversal C.projection C.point A.map L lift C.covering K mixed r hr
    l first last inj ran
  have start : delta A.map h (l 0) ≠ 0 := by rwa [first]
  refine ⟨l,hl,start,?_⟩
  intro t
  have lt : 0 < t.val := lt_of_le_of_ne bot_le fun e => by
    apply start
    rw [e]
    exact t.property
  exact slope_in_frame o w A.map h l t (pos _ lt (root_lt_one A.map h K l hl start t))
    (smooth _ t.property) (transverse _)

/-- The signed sum in the exact preferred subgroup equals the image of q
for a small transverse immersed raise. There is no assumption on the
inversion action on double cosets. -/
theorem height_preferred
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q)) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s = SignedTarget.iota _ (q A base accessPath fi gi reg) := by
  refine height_preferred_of_adapted o w A base accessPath fi gi reg h s imm transverse smooth ?_
  intro K _ mixed
  exact adapted_mixed_component o w A base accessPath fi gi reg h transverse smooth K mixed

end SurfaceConcordance.Geometric
