import SurfaceConcordance.SevenBallFrame
import SurfaceConcordance.SevenBallSurface
import SurfaceConcordance.BlockSmooth

/-! One stabilized ambient manifold and one framed transverse sphere pair, before any choice of genus or finite index set. -/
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

/-- The swap puts the two factor spheres in the order used in Section 7. -/
def interchange : Diffeomorph (𝓡 4) (𝓡 4) PairSpace PairSpace ∞ :=
  (sphereEquiv.symm.trans (Diffeomorph.prodComm (𝓡 2) (𝓡 2) Round Round ∞)).trans sphereEquiv

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P]

/-- The full quantifier order of the fixed ambient construction. In particular
the left arc and the whole right sphere pair are protected simultaneously. -/
def Uniform (P : Type) [TopologicalSpace P] [ChartedSpace (Euc 3) P] (a b : Round) : Prop :=
  ∃ (o : OrientedAtlas 4 (P × Ang)) (p : OrientedAtlas 4 PairSpace)
    (D : Disks 4 Unit (P × Ang)) (T : Disks 4 Unit PairSpace),
    Positive o (D.e ()) ∧ Positive p (T.e ()) ∧ Nonempty (Extension D) ∧ Nonempty (Extension T) ∧
    (∀ z ∈ range (D.e ()), z.2 ∉ closedArc) ∧
    (∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ b) ∧
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (Euc 4) W),
      T2Space W ∧ SecondCountableTopology W ∧ CompactSpace W ∧ ConnectedSpace W ∧
      IsManifold (𝓡 4) ∞ W ∧ Nonempty (OrientedAtlas 4 W) ∧
      ∃ (ψ : Sum.Glue.Rim ≃ₜ Sum.Glue.Rim) (G : Six.Step W D T ψ) (i : P × Ang → W) (j : PairSpace → W)
        (g d : C(Round,W)),
        FirstReflection ψ ∧ ExteriorMap D G.base i ∧ ExteriorMap T (G.limb ()) j ∧
        SmoothClosedSide D G.base ∧ SmoothClosedSide T (G.limb ()) ∧
        InjOn i (range (D.e ()))ᶜ ∧ InjOn j (range (T.e ()))ᶜ ∧
        IsOpen (i '' (range (D.e ()))ᶜ) ∧ IsOpen (j '' (range (T.e ()))ᶜ) ∧
        Disjoint (i '' (range (D.e ()))ᶜ) (j '' (range (T.e ()))ᶜ) ∧
        (∀ z : P × Ang, z.2 ∈ short → z ∉ range (D.e ())) ∧
        (∀ x, g x = j (a,x)) ∧ (∀ y, d y = j (y,b)) ∧
        range g ∪ range d ⊆ j '' (range (T.e ()))ᶜ ∧
        IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d ∧
        Framed d ∧ g b = d a ∧ (range g ∩ range d).Subsingleton ∧
        NormalSurjective pairModel (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (b,a)

theorem uniform_stabilization [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [SecondCountableTopology P] [IsManifold (𝓡 3) ∞ P] (ori : OrientedAtlas 3 P) (a b : Round) :
    Uniform P a b := by
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  obtain ⟨o⟩ := angular_product ori
  obtain ⟨p⟩ := sphere_product
  obtain ⟨D,dp,_,cd,av,_,ed⟩ := uniform_ball o x
  obtain ⟨T,tp,_,ct,avoid,et⟩ := factor_ball p a b
  obtain ⟨W,tw,cw,haus,count,compact,connected,sw,ow,ψ,G,i,j,reflected,l,r,leftGerm,rightGerm⟩ :=
    External.oriented_reflected_sum o p D T dp tp
  letI := tw
  letI := cw
  letI := haus
  letI := count
  letI := sw
  have ij := r.inj (G.right ()).injective
  have sep (z : PairSpace) (h : z.1 = a ∨ z.2 = b) : z ∉ range (T.e ()) := by
    intro hz
    exact h.elim (avoid z hz).1 (avoid z hz).2
  let J := j ∘ (Prod.swap : PairSpace → PairSpace)
  have swaploc (z : PairSpace) (h : z.swap ∉ range (T.e ())) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ J z :=
    (interchange.isLocalDiffeomorph z).comp (K:=𝓡 4) (P:=W) (r _ h).2
  have ht (z : PairSpace) (hz : z.1 = b ∨ z.2 = a) : z.swap ∉ range (T.e ()) :=
    sep z.swap hz.symm
  obtain ⟨eg,edual,one,tr⟩ := factor_emb J b a
    (fun z u hz hu e => Prod.swap_injective (ij (ht z hz) (ht u hu) e))
    (fun z hz => swaploc z (ht z hz))
  let g : C(Round,W) := ⟨J ∘ meridian a,eg.contMDiff.continuous⟩
  let d : C(Round,W) := ⟨J ∘ parallelSphere b,edual.contMDiff.continuous⟩
  let e : C(Sum.Glue.Disk,PairSpace) := ⟨Prod.swap ∘ T.e (),continuous_swap.comp (T.e ()).continuous⟩
  let T' := singletonDisk e (Prod.swap_injective.comp (T.inj ()))
  have off (z : PairSpace) (h : z ∉ range (T'.e ())) : z.swap ∉ range (T.e ()) := by
    rintro ⟨t,eq⟩
    exact h ⟨t,(congrArg Prod.swap eq).trans (Prod.swap_swap z)⟩
  have frame : Framed d := by
    apply factor_framed J b T' _ (fun z hz => swaploc z (off z hz)) _ d (fun _ => rfl)
    · exact fun x hx y hy eq => Prod.swap_injective (ij (off _ hx) (off _ hy) eq)
    · rintro _ ⟨t,rfl⟩
      exact (avoid _ (mem_range_self t)).2
  refine ⟨o,p,D,T,dp,tp,ed,et,av,avoid,W,tw,cw,haus,count,compact,connected,sw,ow,
    ψ,G,i,j,g,d,reflected,l,r,leftGerm,rightGerm,l.inj G.left.injective,ij,
    l.open_image cd.isClosed_range.isOpen_compl (Subset.refl _),
    r.open_image ct.isClosed_range.isOpen_compl (Subset.refl _),
    disjoint_exteriors G l r,fun z hz h => av z h (arc_contains hz),
    fun _ => rfl,fun _ => rfl,?_,eg,edual,frame,rfl,one,tr⟩
  rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact ⟨(a,z),sep _ (.inl rfl),rfl⟩
  · exact ⟨(z,b),sep _ (.inr rfl),rfl⟩

/-- Instantiation on the actual double constructed in Section 5. -/
theorem graph_stabilization (a b : Round) :
    ∃ c : ChartedSpace (Euc 3) N, letI := c
      IsManifold (𝓡 3) ∞ N ∧ Nonempty (OrientedAtlas 3 N) ∧ Uniform N a b := by
  obtain ⟨count,ch,sm,⟨o⟩⟩ := double_oriented
  letI := count
  letI := ch
  letI := sm
  exact ⟨ch,sm,⟨o⟩,uniform_stabilization o a b⟩
end SurfaceConcordance.GraphBuild.Stabilize
