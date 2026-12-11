import SurfaceConcordance.SevenBallConnect

/-! An open path-connected neighborhood across a seam, avoiding two prescribed compact sets. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y] [ChartedSpace (Euc 4) W]
    [T2Space X] [T2Space Y] [T2Space W]
    {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim4 ≃ₜ Rim4}
    {i : X → W} {j : Y → W}

theorem passage_open (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (r : ExteriorMap T (G.limb ()) j)
    {L A : Set X} {R B : Set Y} (lc : IsConnected L) (rc : IsConnected R)
    (left : range (D.e ()) ⊆ L) (right : range (T.e ()) ⊆ R)
    (ca : IsCompact A) (cb : IsCompact B) (la : Disjoint L A) (rb : Disjoint R B)
    (x : X) (xl : x ∈ L) (xd : x ∉ range (D.e ()))
    (y : Y) (yr : y ∈ R) (yt : y ∉ range (T.e ())) :
    ∃ U : Set W, IsOpen U ∧ IsPathConnected U ∧ i x ∈ U ∧ j y ∈ U ∧
       Disjoint U (i '' A) ∧ Disjoint U (j '' B) := by
  letI : LocallyPathConnectedSpace W := chart_locallyPathConnected (𝓡 4)
  have ad : A ⊆ (range (D.e ()))ᶜ := fun _ ha hd => disjoint_left.mp la (left hd) ha
  have bt : B ⊆ (range (T.e ()))ᶜ := fun _ hb ht => disjoint_left.mp rb (right ht) hb
  let V := (i '' A ∪ j '' B)ᶜ
  have op : IsOpen V := ((ca.image_of_continuousOn
    (fun z hz => (l z (ad hz)).2.contMDiffAt.continuousAt.continuousWithinAt)).isClosed.union
    (cb.image_of_continuousOn
    (fun z hz => (r z (bt hz)).2.contMDiffAt.continuousAt.continuousWithinAt)).isClosed).isOpen_compl
  have sub : passage G L R ⊆ V := by
    rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩) (⟨t,ht,e⟩|⟨t,ht,e⟩)
    · rw [(l t (ad ht)).1] at e
      have eq : t = u.val := congrArg Subtype.val (G.left.injective e)
      exact disjoint_left.mp la hu (eq ▸ ht)
    · rw [(r t (bt ht)).1] at e
      obtain ⟨s,_,h⟩ := (G.seam () _ _).mp e.symm
      exact bt ht ⟨rim s,congrArg Subtype.val h⟩
    · rw [(l t (ad ht)).1] at e
      obtain ⟨s,h,_⟩ := (G.seam () _ _).mp e
      exact ad ht ⟨rim (ψ s),congrArg Subtype.val h⟩
    · rw [(r t (bt ht)).1] at e
      have eq : t = v.val := congrArg Subtype.val ((G.right ()).injective e)
      exact disjoint_left.mp rb hv (eq ▸ ht)
  have start : i x ∈ passage G L R := .inl ⟨⟨x,outside_remains D xd⟩,xl,(l _ xd).1.symm⟩
  have finish : j y ∈ passage G L R := .inr ⟨⟨y,outside_remains T yt⟩,yr,(r _ yt).1.symm⟩
  have op' : IsOpen (connectedComponentIn V (i x)) := op.connectedComponentIn
  have incl := (passage_connected G eD eT lc rc left right).2.subset_connectedComponentIn start sub
  refine ⟨_,op',op'.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (sub start)),incl start,incl finish,?_,?_⟩
  · exact disjoint_left.mpr (fun _ hz ha => connectedComponentIn_subset V _ hz (.inl ha))
  · exact disjoint_left.mpr (fun _ hz hb => connectedComponentIn_subset V _ hz (.inr hb))

end SurfaceConcordance.GraphBuild.Stabilize
