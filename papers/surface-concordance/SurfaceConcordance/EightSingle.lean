import SurfaceConcordance.SevenStabMinimum
import SurfaceConcordance.SevenTubeApply
import SurfaceConcordance.MoveConsequences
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
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y] [ConnectedSpace Y]

variable {f : C(S,X)} (B : Patch f) (sm : B.Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

def finish := B.finalMap (B.smooth sm ef.contMDiff).continuous

theorem finish_emb : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (finish B sm ef) := by
  exact B.embedding sm ef (t:=1) (by
    intro h
    have hh : (1:ℝ) = 1/2 := congrArg Subtype.val h
    norm_num at hh)

def DualPoint (f : C(S,X)) (d : C(Round,X)) (s : S) (a : Round) : Prop :=
  f s = d a ∧ (range f ∩ range d).Subsingleton ∧
    NormalSurjective GraphBuild.Stabilize.pairModel (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) (s,a)

theorem DualPoint.reg {d : C(Round,X)} {s : S} {a : Round} (h : DualPoint f d s a)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (z : S × Round) (eq : f z.1 = d z.2) :
    NormalSurjective GraphBuild.Stabilize.pairModel (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z := by
  have same : f z.1 = f s := h.2.1 ⟨mem_range_self _,⟨_,eq.symm⟩⟩ ⟨mem_range_self _,⟨_,h.1.symm⟩⟩
  have p : z = (s,a) := Prod.ext (ef.isEmbedding.injective same)
    (ed.isEmbedding.injective (eq.symm.trans (same.trans h.1)))
  exact p.symm ▸ h.2.2

theorem near_dual {d : C(Round,X)} (miss : Disjoint (range d) (range B.P))
    {z : S} (h : f z ∈ range d) :
    ∀ᶠ y in 𝓝 z,∀ t, B.move (y,t) = f y := by
  have out : z ∉ B.active := by
    rintro ⟨x,_,rfl⟩
    exact disjoint_left.mp miss h ⟨_,(B.initial x).symm⟩
  filter_upwards [B.active_compact.isClosed.isOpen_compl.mem_nhds out] with y hy t
  exact B.stationary y t hy

theorem finish_dual {d : C(Round,X)} (miss : Disjoint (range d) (range B.P))
    {s : S} {a : Round} (meet : DualPoint f d s a) :
    DualPoint (finish B sm ef) d s a := by
  have near := near_dual B miss (show f s ∈ range d from ⟨a,meet.1.symm⟩)
  refine ⟨(near.self_of_nhds 1).trans meet.1,?_,?_⟩
  · have sub : range (finish B sm ef) ∩ range d ⊆ range f ∩ range d := by
      rintro _ ⟨⟨y,rfl⟩,hd⟩
      refine ⟨⟨y,?_⟩,hd⟩
      by_cases hy : y ∈ range B.j
      · obtain ⟨x,rfl⟩ := hy
        exact (disjoint_left.mp miss hd ⟨_,(B.on_patch x 1).symm⟩).elim
      exact (B.outside y 1 hy).symm
    exact fun _ h _ k => meet.2.1 (sub h) (sub k)
  · have eq : (finish B sm ef ∘ Prod.fst : S × Round → X) =ᶠ[𝓝 (s,a)] f ∘ Prod.fst :=
      (show (finish B sm ef : S → X) =ᶠ[𝓝 s] f from near.mono fun _ h => h 1).comp_tendsto
        continuous_fst.continuousAt
    unfold NormalSurjective
    rw [eq.mfderiv_eq (I:=GraphBuild.Stabilize.pairModel) (I':=𝓡 4)]
    exact meet.2.2

theorem moved_patch (j : X → Y) (V : Set X) (inj : InjOn j V)
    (loc : ∀ x ∈ V,IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (sub : range f ⊆ V) (inside : range B.P ⊆ V) :
    let g := protectedMap j V loc f sub
    ∃ (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (Q : Patch g) (sq : Q.Smooth),
      Q.j = B.j ∧ (∀ z,Q.P z = j (B.P z)) ∧
      (∀ z,Q.move z = j (B.move z)) ∧ ∀ y,finish Q sq eg y = j (finish B sm ef y) := by
  let g := protectedMap j V loc f sub
  have eg := protected_embedding j V inj loc ef sub
  have agree : EqOn g (j ∘ f) (f ⁻¹' V) := fun _ _ => rfl
  have no : g ⁻¹' (j '' V) ⊆ f ⁻¹' V := fun y _ => sub (mem_range_self y)
  let Q := B.transfer j V inj loc agree no inside
  have smq : Q.Smooth := B.transfer_smooth j V inj loc agree no inside sm
  have eq (z : S × I) : Q.move z = j (B.move z) := by
    obtain ⟨x,r⟩ := z
    by_cases hx : x ∈ range B.j
    · obtain ⟨y,rfl⟩ := hx
      rw [B.on_patch]
      exact Q.on_patch y r
    rw [B.outside _ _ hx,Q.outside _ _ hx]
    rfl
  exact ⟨eg,Q,smq,rfl,fun _ => rfl,eq,fun y => eq (y,1)⟩

end SurfaceConcordance.CompactExample
