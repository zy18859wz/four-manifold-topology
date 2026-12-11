import SurfaceConcordance.SevenTubeStabilize
import SurfaceConcordance.SevenBallOpen
import SurfaceConcordance.SevenFamily

/-! Apply the surface surgery to the actual two open exteriors. Choosing
an ambient W or a dual for an individual pair is unnecessary. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band Band.Family Exterior CircleCount GraphBuild.Stabilize
open scoped symmDiff
variable {S W : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

open Sum.Glue GraphBuild GraphBuild.Separation
attribute [local instance] sphereAtlas sphereManifold angularAtlas angularManifold productAtlas productManifold
variable {P : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 3) ∞ P] [T2Space P] [CompactSpace P] [ConnectedSpace P] [SecondCountableTopology P]

/-- All data are outputs. The two actual sphere maps and ambient inclusion
belong to a fixed gluing, and precede any choice of the finite index sets. -/
def Applied (i : P × Ang → W) (g d : C(Round,W)) (a b : Round) (f : C(S,P))
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (v : S) (Z : Set P)
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun n m => Disjoint (range (B n).P) (range (B m).P))
    (sm : ∀ n,(B n).Smooth) : Prop :=
  let ε := zero_embedding ef
  ∃ (old : C(S,W)) (s : S) (p : Path v s) (O R : Set S)
    (F : C(S,W)) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (B' : ℕ+ → Patch F)
    (disj' : Pairwise fun l k => Disjoint (range (B' l).P) (range (B' k).P))
    (sm' : ∀ n,(B' n).Smooth),
    (∀ y,old y = i (f y,0)) ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ old ∧
    s ∈ O ∧ v ∈ R ∧ IsOpen O ∧ IsOpen R ∧ O ⊆ f ⁻¹' interior Z ∧
    R ⊆ f ⁻¹' interior Z ∧ Disjoint O R ∧ (∀ r,f (p r) ∈ interior Z) ∧
    (∀ x,x ∉ O → F x = old x) ∧
    (∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ u,F (k u) = old (k u)) ∧
    (∀ e : F v = old v,FundamentalGroup.mapOfEq F e = FundamentalGroup.map old v) ∧
    (∀ n,(B' n).j = (B n).j ∧ (B' n).active = (B n).active ∧
      ∀ z,(B' n).P z = i ((B n).P z)) ∧
    (∀ L x,F x = old x → member B' L disj' sm' eF x = i (member B L disj sm ε x)) ∧
    (∀ L K z,F z.1 = old z.1 →
      (track B' L K disj' sm' eF).map z = Prod.map i id ((track B L K disj sm ε).map z)) ∧
    (∀ L K z,F z.1 ≠ old z.1 →
      (track B' L K disj' sm' eF).map z = (F z.1,z.2) ∧
      Prod.map i id ((track B L K disj sm ε).map z) = (old z.1,z.2)) ∧
    FamilyConclusion B' disj' sm' eF old d v s a p R ∧
    ∃ (U : Set W) (k : V → S),k 0 = s ∧ Function.Injective k ∧ Patch.Etale (n:=2) k ∧
      range k ⊆ O ∧ ∃ A : Strip old g U k (pole b),(F : S → W) = A.replace

variable {D : Disks 4 Unit (P × Ang)} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : P × Ang → W} {j : PairSpace → W} {a b : Round}

theorem apply_family (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (r : ExteriorMap T (G.limb ()) j)
    (av : ∀ z ∈ range (D.e ()),z.2 ∉ closedArc)
    (avoid : ∀ z ∈ range (T.e ()),z.1 ≠ a ∧ z.2 ≠ b)
    (g d : C(Round,W)) (gm : ∀ x,g x = j (a,x)) (dm : ∀ y,d y = j (y,b))
    (hs : range g ∪ range d ⊆ j '' (range (T.e ()))ᶜ)
    (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (frame : Framed d) (meet : g b = d a) (single : (range g ∩ range d).Subsingleton)
    (tr : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (b,a))
    (f : C(S,P)) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v : S) (Z : Set P) (hv : f v ∈ interior Z)
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun n m => Disjoint (range (B n).P) (range (B m).P))
    (sm : ∀ n,(B n).Smooth) (small : ∀ n,range (B n).P ⊆ Zᶜ ×ˢ short) :
    Applied i g d a b f ef v Z B disj sm := by
  let K : Set (P × Ang) := (range (D.e ()))ᶜ
  have sub : (univ : Set P) ×ˢ short ⊆ K :=
    fun z hz h => av z h (arc_contains hz.2)
  have oldin : range (zero f) ⊆ K := by
    rintro _ ⟨y,rfl⟩
    exact sub ⟨mem_univ _,short_arc.2.1⟩
  have inside (n) : range (B n).P ⊆ K :=
    fun _ h => sub ⟨mem_univ _,(small n h).2⟩
  have loc : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i x := fun x h => (l x h).2
  let old := protectedMap i K loc (zero f) oldin
  have eo (y) : old y = i (f y,0) := rfl
  obtain ⟨eold,C,dc,sc,ce,cm,ct⟩ :=
    protected_family i K (l.inj G.left.injective) loc B disj sm (zero_embedding ef) oldin inside
  have oldstrip : range old ⊆ i '' (univ ×ˢ short) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨(f y,0),⟨mem_univ _,short_arc.2.1⟩,rfl⟩
  have carried n : range (C n).P ⊆ i '' (Zᶜ ×ˢ short) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(B n).P z,small n (mem_range_self z),((ce n).2.2 z).symm⟩
  have sep := disjoint_exteriors G l r
  have dis : Disjoint (range old) (range g) :=
    sep.mono (oldstrip.trans (image_mono sub)) (subset_union_left.trans hs)
  have miss n : Disjoint (range d) (range (C n).P) := by
    apply sep.symm.mono (subset_union_right.trans hs)
    rintro _ ⟨z,rfl⟩
    exact ⟨(B n).P z,inside n (mem_range_self z),((ce n).2.2 z).symm⟩
  have away n : Disjoint (f ⁻¹' interior Z) (range (C n).j) := by
    rw [(ce n).1]
    exact disjoint_left.mpr fun x hx hj => (small n (inP B hj)).1 (interior_subset hx)
  have region : ∀ s ∈ f ⁻¹' interior Z,∃ U : Set W,IsOpen U ∧ IsPathConnected U ∧
      old s ∈ U ∧ g (-b) ∈ U ∧ Disjoint (U ∪ range old) (range d) ∧
      ∀ n,Disjoint (U ∪ range g) (range (C n).P) := by
    intro s hz
    obtain ⟨U,o,pc,start,finish,off,safe⟩ :=
      attachment_open G eD eT l r av avoid g d gm dm (Z:=Z) (f s) hz
    exact ⟨U,o,pc,start,finish,off.mono_left (union_subset_union_right _ oldstrip),
      fun n => safe.mono_right (carried n)⟩
  obtain ⟨s,p,O,R,F,eF,B',disj',sm',so,vr,oo,orr,os,rs,or',path,out,paths,pi,eqs,
      mem,tracks,moved,all,formula⟩ :=
    stabilize_family old g d eold hg hd frame dis b a meet single tr C dc sc v
      (f ⁻¹' interior Z) (isOpen_interior.preimage f.continuous) hv away miss region
  refine ⟨old,s,p,O,R,F,eF,B',disj',sm',eo,eold,so,vr,oo,orr,os,rs,or',path,out,paths,pi,?_,
    fun L x h => (mem L x h).trans (cm L x),fun L K z h => (tracks L K z h).trans (ct L K z),
    ?_,all,formula⟩
  · intro n
    exact ⟨(eqs n).1.trans (ce n).1,(eqs n).2.2.trans (ce n).2.1,
      fun z => (congrFun (congrArg DFunLike.coe (eqs n).2.1) z).trans ((ce n).2.2 z)⟩
  · intro L K z h
    have H := moved L K z h
    exact ⟨H.1,(ct L K z).symm.trans H.2⟩

end SurfaceConcordance.Handle
