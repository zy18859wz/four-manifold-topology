import SurfaceConcordance.BlockSmooth

/-! The graph-of-spaces theorem for actual closed gluings of compact
manifolds. The edge monomorphisms in the application are proved below. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Topological finite-dimensional manifold, possibly with boundary. -/
def ManifoldType (X : Type) [TopologicalSpace X] : Prop :=
  (∃ n : ℕ, Nonempty (ChartedSpace (Euc n) X)) ∨
  ∃ n : ℕ, Nonempty (ChartedSpace (EuclideanHalfSpace (n+1)) X)
theorem OrientedBody.kind {X : Type} [TopologicalSpace X] {U : Set X} (o : OrientedBody X U) :
    ManifoldType X :=
  let ⟨c,_⟩ := o.2
  .inr ⟨2,⟨c⟩⟩

end SurfaceConcordance.GraphBuild
namespace SurfaceConcordance.External
open GraphBuild

/-- Hatcher 1B.11, two vertices and finitely many parallel edges. The
individual attaching maps are *embeddings* into compact manifolds and
their images on each side are pairwise disjoint. Hence the ordinary
pushout is a homotopy pushout. No information about the embeddings of
a boundary into either piece is part of the conclusion. -/
axiom aspherical_pushout {X Y T A ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace A] [T2Space X] [T2Space Y] [T2Space T] [T2Space A]
    [CompactSpace X] [CompactSpace Y] [CompactSpace T] [CompactSpace A]
    [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace T]
    [Finite ι] [Nonempty ι] (D : Seam A X Y) (e : ι → C(T,A))
    (emb : ∀ i, Function.Injective (e i)) (dis : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
    (all : ∀ a, ∃ i t, e i t = a)
    (mx : ManifoldType X) (my : ManifoldType Y) (mt : ManifoldType T)
    (ax : HasContractibleCover X) (ay : HasContractibleCover Y) (at' : HasContractibleCover T)
    (left : ∀ i z, Function.Injective (FundamentalGroup.map (D.left.comp (e i)) z))
    (right : ∀ i z, Function.Injective (FundamentalGroup.map (D.right.comp (e i)) z)) :
    HasContractibleCover D.Space ∧ (∀ x, Function.Injective (FundamentalGroup.map D.L x)) ∧
      (∀ y, Function.Injective (FundamentalGroup.map D.R y))

/-- Hatcher 2.45, using triangulability of smooth manifolds. -/
axiom aspherical_torsion_free {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [PathConnectedSpace X] (m : ClosedOriented n X)
    (a : HasContractibleCover X) (x : X) (γ : FundamentalGroup X x)
    (k : ℕ) (hk : 0 < k) (h : γ ^ k = 1) : γ = 1

end SurfaceConcordance.External
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem prod_asph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : HasContractibleCover X) (b : HasContractibleCover Y) : HasContractibleCover (X × Y) := by
  obtain ⟨E,t,p,c,s,h⟩ := a
  obtain ⟨F,t',q,d,r,k⟩ := b
  exact ⟨E × F,inferInstance,⟨Prod.map p q,p.continuous.prodMap q.continuous⟩,
    Raised.covering_prod c d,s.prodMap r,inferInstance⟩

theorem interval_asph : HasContractibleCover I := by
  refine ⟨I,inferInstance,.id _,?_,Function.surjective_id,
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact IsCoveringMapOn.of_isLocalHomeomorphOn continuous_id
    (Homeomorph.refl I).isLocalHomeomorph.isLocalHomeomorphOn

theorem circle_asph : HasContractibleCover Cycle := by
  refine ⟨ℝ,inferInstance,ang,AddCircle.isCoveringMap_coe (1:ℝ),?_,inferInstance⟩
  exact fun u => ⟨(AddCircle.equivIco (1:ℝ) 0 u).val,AddCircle.coe_equivIco⟩

theorem product_asph : HasContractibleCover Q := prod_asph surface_asph interval_asph
theorem annulus_asph : HasContractibleCover Ann := prod_asph interval_asph circle_asph

theorem longitude_ext : ∃ b : C(Cycle,I), ∀ x : I, b (longitude x) = x := by
  obtain ⟨b,h⟩ := (⟨Subtype.val,continuous_subtype_val⟩ : C(I,ℝ)).exists_extension'
    (longitude.continuous.isClosedEmbedding longitude_inj)
  refine ⟨⟨fun y => projIcc 0 1 zero_le_one (b y),
    (continuous_projIcc (h:=zero_le_one)).comp b.continuous⟩,fun x => ?_⟩
  change projIcc 0 1 zero_le_one (b (longitude x)) = x
  rw [show b (longitude x) = x.val from congrFun h x,projIcc_of_mem _ x.property]

theorem top_injective (z : Ann) : Function.Injective (FundamentalGroup.map topAnn z) := by
  obtain ⟨b,h⟩ := longitude_ext
  let r : C(Q,Ann) := ⟨fun q => (b (foldTile q.1).val.1,longitudinal q.1),
    (b.continuous.comp ((continuous_subtype_val.comp (foldTile.continuous.comp
      continuous_fst)).fst)).prodMk (longitudinal.continuous.comp continuous_fst)⟩
  exact retract_loop topAnn r (ContinuousMap.ext (fun t => Prod.ext (h t.1) rfl)) _

def stripSide : C(Ann,Ann × Cycle) :=
  ⟨fun z => ((0,longitude z.1),z.2), (continuous_const.prodMk
    (longitude.continuous.comp continuous_fst)).prodMk continuous_snd⟩

theorem side_injective (z : Ann) : Function.Injective (FundamentalGroup.map sideAnn z) := by
  obtain ⟨b,h⟩ := longitude_ext
  let r : C(Ann × Cycle,Ann) := ⟨fun z => (b z.1.2,z.2),
    (b.continuous.comp continuous_fst.snd).prodMk continuous_snd⟩
  have hi := retract_loop stripSide r (ContinuousMap.ext (fun t => Prod.ext (h t.1) rfl)) z
  let p : C(Ann × Cycle,V) := ⟨joint.q,joint.continuous_q⟩
  have eq (a : FundamentalGroup Ann z) :
      FundamentalGroup.map (p.comp stripSide) z a =
      FundamentalGroup.map p (stripSide z) (FundamentalGroup.map stripSide z a) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  intro u v e
  change FundamentalGroup.map (p.comp stripSide) z u = FundamentalGroup.map (p.comp stripSide) z v at e
  rw [eq,eq] at e
  apply hi
  apply CategoryTheory.End.ext
  exact joint.cov.injective_path_homotopic_map _ _ (congrArg (fun w => w.asHom) e)

theorem attach_result : HasContractibleCover M ∧
    (∀ q, Function.Injective (FundamentalGroup.map attach.L q)) ∧
    (∀ v, Function.Injective (FundamentalGroup.map attach.R v)) := by
  letI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  exact External.aspherical_pushout attach (fun _ : Unit => ContinuousMap.id Ann)
    (fun _ => Function.injective_id) (fun i j ne => False.elim (ne (Subsingleton.elim i j)))
    (fun z => ⟨(),z,rfl⟩) q_oriented.kind twisted_oriented.kind
    (.inr ⟨1,External.annulus_chart⟩) product_asph Klein.aspherical annulus_asph
    (fun _ => top_injective) (fun _ => side_injective)

theorem block_aspherical : HasContractibleCover M := attach_result.1
theorem q_injective (q : Q) : Function.Injective (FundamentalGroup.map attach.L q) :=
  attach_result.2.1 q
theorem v_injective (v : V) : Function.Injective (FundamentalGroup.map attach.R v) :=
  attach_result.2.2 v
end SurfaceConcordance.GraphBuild
