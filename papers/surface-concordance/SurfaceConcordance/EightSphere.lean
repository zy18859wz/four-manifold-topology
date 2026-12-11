import SurfaceConcordance.EightPersists
import SurfaceConcordance.SevenBallUniform
import SurfaceConcordance.SevenBallOpen
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (Euc 4) Z] [IsManifold (𝓡 4) ∞ Z] [ConnectedSpace Z]
set_option Elab.async false

variable {D : Disks 4 Unit Z} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : Z → X} {j : PairSpace → X} {a c : Round}

theorem spheres
    (G : Step X D T ψ) (r : ExteriorMap T (G.limb ()) j)
    (avoid : ∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ c) :
    ∃ g d : C(Round,X), (∀ x, g x = j (a,x)) ∧ (∀ y, d y = j (y,c)) ∧
      range g ∪ range d ⊆ j '' (range (T.e ()))ᶜ ∧
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d ∧
      Framed d ∧ DualPoint g d c a := by
  have ij := r.inj (G.right ()).injective
  have sep (z : PairSpace) (h : z.1 = a ∨ z.2 = c) : z ∉ range (T.e ()) := by
    intro hz
    exact h.elim (avoid z hz).1 (avoid z hz).2
  let J := j ∘ (Prod.swap : PairSpace → PairSpace)
  have swaploc (z : PairSpace) (h : z.swap ∉ range (T.e ())) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ J z :=
    (interchange.isLocalDiffeomorph z).comp (K:=𝓡 4) (P:=X) (r _ h).2
  have ht (z : PairSpace) (hz : z.1 = c ∨ z.2 = a) : z.swap ∉ range (T.e ()) :=
    sep z.swap hz.symm
  obtain ⟨eg,edual,one,tr⟩ := factor_emb J c a
    (fun z u hz hu e => Prod.swap_injective (ij (ht z hz) (ht u hu) e))
    (fun z hz => swaploc z (ht z hz))
  let g : C(Round,X) := ⟨J ∘ meridian a,eg.contMDiff.continuous⟩
  let d : C(Round,X) := ⟨J ∘ parallelSphere c,edual.contMDiff.continuous⟩
  let e : C(Sum.Glue.Disk,PairSpace) := ⟨Prod.swap ∘ T.e (),continuous_swap.comp (T.e ()).continuous⟩
  let T' := singletonDisk e (Prod.swap_injective.comp (T.inj ()))
  have off (z : PairSpace) (h : z ∉ range (T'.e ())) : z.swap ∉ range (T.e ()) := by
    rintro ⟨t,eq⟩
    exact h ⟨t,(congrArg Prod.swap eq).trans (Prod.swap_swap z)⟩
  have frame : Framed d := by
    apply factor_framed J c T' _ (fun z hz => swaploc z (off z hz)) _ d (fun _ => rfl)
    · exact fun x hx y hy eq => Prod.swap_injective (ij (off _ hx) (off _ hy) eq)
    · rintro _ ⟨t,rfl⟩
      exact (avoid _ (mem_range_self t)).2
  refine ⟨g,d,fun _ => rfl,fun _ => rfl,?_,eg,edual,frame,rfl,one,tr⟩
  rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact ⟨(a,z),sep _ (.inl rfl),rfl⟩
  · exact ⟨(z,c),sep _ (.inr rfl),rfl⟩


theorem left_disk {f : C(S,Z)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (o : OrientedAtlas 4 Z) {A : Set Z} (ca : IsCompact A) (p : S) (hp : f p ∉ A) :
    ∃ (L : Set Z) (D : Disks 4 Unit Z), IsOpen L ∧ IsConnected L ∧ f p ∈ L ∧
      Disjoint L A ∧ Positive o (D.e ()) ∧ Nonempty (Extension D) ∧ range (D.e ()) ⊆ L ∧
      range f ∪ A ⊆ (range (D.e ()))ᶜ := by
  letI : LocallyPathConnectedSpace Z := chart_locallyPathConnected (𝓡 4)
  let L := connectedComponentIn Aᶜ (f p)
  have op : IsOpen L := ca.isClosed.isOpen_compl.connectedComponentIn
  have lp : f p ∈ L := mem_connectedComponentIn (show f p ∈ Aᶜ from hp)
  have dis : Disjoint L A := disjoint_left.mpr fun _ hz => connectedComponentIn_subset Aᶜ _ hz
  obtain ⟨z,hz⟩ := lower_dimensional_image (𝓡 2) (n:=4) (by simp) f
    (ef.contMDiff.mdifferentiable (by simp)) _ op ⟨_,lp⟩
  obtain ⟨e,pos,_,sub⟩ := positive_ball o (op.sdiff (isCompact_range f.continuous).isClosed) hz
  let D := singletonDisk e pos.1
  refine ⟨L,D,op,isConnected_connectedComponentIn_iff.mpr hp,lp,dis,pos,
    External.disk_extension (n:=4) (by decide) (𝓡 4) D (fun _ => pos.2.1),
    sub.trans sdiff_subset,?_⟩
  exact fun _ hx h => hx.elim (sub h).2 (disjoint_left.mp dis (sub h).1)

end SurfaceConcordance.CompactExample
