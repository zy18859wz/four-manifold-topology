import SurfaceConcordance.OrientedTransverse

/-! An oriented circuit and signed zeros on every ordered component with
nontrivial label, including those with self-dual label. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Raised OrientedCurve HeightCrossings CircleCount FamilyParity
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [SecondCountableTopology S] [SecondCountableTopology X]
    [T2Space S] [T2Space X] [CompactSpace S] [ConnectedSpace X] [ConnectedSpace S]
    {f g : C(S,X)} (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (base : S) {x : X} (accessPath : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (h : C(S × I,ℝ)) (s : Raised.Small h)

include fi gi reg s in
/-- The traversal starts off the zero set so all its roots are interior.
The sign uses the ordered sheet Jacobian in space, height, time order. -/
theorem nonidentity_signed_circle
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ u, HeightSigns.frameVolume (doubleMatrix o w A.map h u) ≠ 0)
    (q : OrderedDouble A.map) (ne : preferredSpatialLabel A base accessPath q ≠ label _ 1) :
    ∃ l : C(I,OrderedDouble A.map), l 1 = l 0 ∧ delta A.map h (l 0) ≠ 0 ∧
      InjOn l (Iio 1) ∧ l '' (Iio 1) = connectedComponent q ∧
      (∀ t : I, 0 < t → t < 1 → GoodVelocity o w A.map l t) ∧
      ∀ t : Roots (along A.map h l), ∃ d : ℝ, d ≠ 0 ∧
        HasDerivAt (HeightCrossings.extend (along A.map h l)) d t.val ∧
        intersectionSign o w A.map h (raisedRoot A.map h l t) = integerSign d := by
  let C := coverFor base accessPath
  let L := initialPathLift A base accessPath
  let lift := initialPathLift_projects A base accessPath
  let _ := chart_locallyPathConnected (M:=X) (𝓡 4)
  have lc := SpatialCount.locallyConstant C.projection C.point A.map L lift C.covering
  have hc : IsCompact (connectedComponent q) := by
    refine (compact_ordered_nonidentity C.projection C.point A.map L lift C.covering).of_isClosed_subset
      isClosed_connectedComponent ?_
    intro u hu eq
    exact ne ((lc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hu).trans eq)
  have inf : Infinite (connectedComponent q) := by
    let _ := (ordered_charts A fi gi reg).some
    let _ := ChartedSpace.locallyConnectedSpace ℝ (OrderedDouble A.map)
    let _ := isCompact_iff_compactSpace.mp hc
    let _ := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := q))
    let _ := (open_charts (connectedComponent q) isOpen_connectedComponent).some
    let _ : T2Space (OrderedDouble A.map) :=
      inferInstanceAs (T2Space {z : (S × I) × (S × I) // _})
    exact Infinite.of_injective _ (External.compact_curve_circle (connectedComponent q)).some.symm.injective
  have smooth (r) := (difference_smooth_of_immersion o w A fi gi h imm r).of_le (m:=1) (by simp)
  have finite := (finite_zeroes A.map h s (immersion_locally_injective imm)
    (simple_discrete A.map h (simple_of_volume o w A.map h (fun r _ => smooth r) transverse))).1
  obtain ⟨u,hu⟩ := (finite.preimage
    (f:=fun z : connectedComponent q => z.val) Subtype.val_injective.injOn).exists_notMem
  have same : connectedComponent q = connectedComponent u.val := connectedComponent_eq u.property
  obtain ⟨l,first,last,inj,ran,pos⟩ :=
    oriented_ordered_circle o w A fi gi reg u.val (same ▸ hc)
  refine ⟨l,last.trans first.symm,fun e => hu (by rw [first] at e; exact e),inj,ran.trans same.symm,pos,?_⟩
  intro t
  have zero : delta A.map h (l t.val) = 0 := t.property
  have lt : 0 < t.val := lt_of_le_of_ne bot_le fun e => hu (by rw [← e,first] at zero; exact zero)
  have gt : t.val < 1 := lt_of_le_of_ne le_top fun e => hu (by rw [e,last] at zero; exact zero)
  obtain ⟨d,nd,hd,M,F,b,he,hF,mat⟩ := slope_in_frame o w A.map h l t (pos _ lt gt)
    (smooth _) (transverse _)
  refine ⟨d,nd,hd,?_⟩
  apply Int.cast_injective (α:=ℝ)
  rw [intersectionSign,integerSign_eq,he,HeightSigns.frameVolume_eq,integerSign_eq]
  exact HeightSigns.derivative_sign M F b d hF mat

end SurfaceConcordance.Geometric
