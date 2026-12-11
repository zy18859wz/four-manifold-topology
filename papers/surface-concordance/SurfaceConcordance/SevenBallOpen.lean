import SurfaceConcordance.SevenBallArc
import SurfaceConcordance.SevenBallPassage

/-! A connected open set for joining the horizontal surface to the first chosen sphere while protecting every patch and the second sphere. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open Band Separation
attribute [local instance] productAtlas productManifold round_connected

variable {P W : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P]
    [T2Space P] [ConnectedSpace P] [CompactSpace P]
    [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    {D : Disks 4 Unit (P × Ang)} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : P × Ang → W} {j : PairSpace → W} {a b : Round}

theorem attachment_open (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (r : ExteriorMap T (G.limb ()) j)
    (av : ∀ z ∈ range (D.e ()), z.2 ∉ closedArc)
    (avoid : ∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ b)
    (g d : C(Round,W)) (gm : ∀ x, g x = j (a,x)) (dm : ∀ y, d y = j (y,b))
    {Z : Set P} (p : P) (hp : p ∈ interior Z) :
    ∃ U : Set W, IsOpen U ∧ IsPathConnected U ∧ i (p,0) ∈ U ∧ g (-b) ∈ U ∧
      Disjoint (U ∪ i '' (univ ×ˢ short)) (range d) ∧
      Disjoint (U ∪ range g) (i '' (Zᶜ ×ˢ short)) := by
  let A := (interior Z)ᶜ ×ˢ closedArc
  let B := (univ : Set Round) ×ˢ {b}
  have ca : IsCompact A := isOpen_interior.isClosed_compl.isCompact.prod arc_closed.isCompact
  have cb : IsCompact B := isCompact_univ.prod isCompact_singleton
  have la : Disjoint (leftPassage p) A := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ (h|h) ha
    · exact h.2 ha.2
    · have ex : x = p := h.1
      exact ha.1 (ex.symm ▸ hp)
  have rb : Disjoint ((univ : Set Round) ×ˢ {b}ᶜ) B :=
    disjoint_left.mpr fun _ h hy => h.2 hy.2
  have left : range (D.e ()) ⊆ leftPassage p := fun z hz => .inl ⟨mem_univ _,av z hz⟩
  have right : range (T.e ()) ⊆ ((univ : Set Round) ×ˢ {b}ᶜ) :=
    fun z hz => ⟨mem_univ _,(avoid z hz).2⟩
  have c : (univ ×ˢ short : Set (P × Ang)) ⊆ (range (D.e ()))ᶜ :=
    fun z hz h => av z h (arc_contains hz.2)
  have k : (a,-b) ∉ range (T.e ()) := fun h => (avoid _ h).1 rfl
  obtain ⟨U,op,pc,start,finish,ua,ub⟩ :=
    passage_open G eD eT l r (left_connected p) (right_connected b) left right ca cb la rb
      (p,0) (.inr ⟨rfl,mem_univ _⟩) (c ⟨mem_univ _,short_arc.2.1⟩)
      (a,-b) ⟨mem_univ _,(ne_neg_of_mem_unit_sphere ℝ b).symm⟩ k
  have dy : range d ⊆ j '' B := by
    rintro _ ⟨t,rfl⟩
    exact ⟨(t,b),⟨mem_univ _,rfl⟩,(dm t).symm⟩
  have ex := disjoint_exteriors G l r
  have dx : range d ⊆ j '' (range (T.e ()))ᶜ :=
    dy.trans (image_mono (fun z hz h => disjoint_left.mp rb (right h) hz))
  have gx : range g ⊆ j '' (range (T.e ()))ᶜ := by
    rintro _ ⟨t,rfl⟩
    exact ⟨(a,t),fun h => (avoid _ h).1 rfl,(gm t).symm⟩
  have za : (Zᶜ ×ˢ short) ⊆ A := fun z hz => ⟨fun h => hz.1 (interior_subset h),arc_contains hz.2⟩
  have zc : (Zᶜ ×ˢ short) ⊆ (range (D.e ()))ᶜ := fun z hz => c ⟨mem_univ _,hz.2⟩
  refine ⟨U,op,pc,start,by rwa [gm],?_,?_⟩
  · exact disjoint_union_left.mpr ⟨ub.mono_right dy,ex.mono (image_mono c) dx⟩
  · exact disjoint_union_left.mpr ⟨ua.mono_right (image_mono za),ex.symm.mono gx (image_mono zc)⟩
end SurfaceConcordance.GraphBuild.Stabilize
