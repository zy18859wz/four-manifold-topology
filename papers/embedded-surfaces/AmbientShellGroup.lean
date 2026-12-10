import AmbientBallGroup

/-! The two applications of van Kampen for a surface contained in a
coordinate ball in a simply connected ambient manifold. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientShellGroup
open RimIncidence
variable {Y : Type} [TopologicalSpace Y]

/-- The outside open set is path connected because the connected shell
meets precisely one of its open components and the whole ambient space
is connected. -/
theorem connected_piece [ConnectedSpace Y] [LocallyPathConnectedSpace Y] (U V : Set Y)
    (hu : IsOpen U) (hv : IsOpen V) (cover : U∪V=univ) (shell : IsConnected (U∩V)) :
    PathConnectedSpace V := by
  haveI : LocallyPathConnectedSpace V := hv.locallyPathConnectedSpace
  obtain ⟨p,hp⟩ := shell.nonempty
  let z : V := ⟨p,hp.2⟩
  let C := connectedComponent z
  let A := Subtype.val '' C
  let N := Subtype.val '' Cᶜ
  have cl : IsClopen C := isClopen_connectedComponent
  have oa : IsOpen A := hv.isOpenEmbedding_subtypeVal.isOpenMap _ cl.isOpen
  have on_ : IsOpen N := hv.isOpenEmbedding_subtypeVal.isOpenMap _ cl.isClosed.isOpen_compl
  have sep : Disjoint A N := Set.disjoint_left.mpr (by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hit⟩
    exact hb ((Subtype.ext hit : b=a) ▸ ha))
  have split : V⊆A∪N := by
    intro y hy
    let y' : V := ⟨y,hy⟩
    by_cases inC : y'∈C
    · exact Or.inl ⟨y',inC,rfl⟩
    · exact Or.inr ⟨y',inC,rfl⟩
  have ap : p∈A := ⟨z,mem_connectedComponent,rfl⟩
  have shellA : U∩V⊆A := shell.isPreconnected.subset_left_of_subset_union oa on_ sep
    (inter_subset_right.trans split) ⟨p,hp,ap⟩
  have sep' : Disjoint (U∪A) N := Set.disjoint_left.mpr (by
    intro y hy hn
    have yn : y∈V := by obtain ⟨v,_,rfl⟩:=hn; exact v.property
    exact sep.le_bot ⟨hy.elim (fun yu=>shellA ⟨yu,yn⟩) id,hn⟩)
  have whole : (univ:Set Y)⊆ (U∪A)∪N := by
    intro y _
    have mem : y∈U∪V := cover ▸ mem_univ _
    exact mem.elim (fun h=>Or.inl (Or.inl h)) (fun h=>(split h).elim (fun a=>Or.inl (Or.inr a)) Or.inr)
  have vgood := isPreconnected_univ.subset_left_of_subset_union (hu.union oa) on_ sep' whole
    (show (univ∩(U∪A)).Nonempty from ⟨p,mem_univ _,Or.inr ap⟩)
  have all : C=univ := eq_univ_of_forall (by
    intro v; by_contra n
    exact sep'.le_bot ⟨vgood (mem_univ v.val),⟨v,n,rfl⟩⟩)
  have conn : IsConnected C := isConnected_connectedComponent
  rw [all] at conn
  haveI : ConnectedSpace V := connectedSpace_iff_univ.mpr conn
  exact PathConnectedSpace.of_locallyPathConnectedSpace

private theorem glue (U V : Set Y) (hu : IsOpen U) (hv : IsOpen V) (cover : U∪V=univ)
    [PathConnectedSpace U] [SimplyConnectedSpace V] [SimplyConnectedSpace ↥(U∩V)] (z : U) :
    Bijective (onLoops (into U) z) := by
  let v := Classical.choice (inferInstance : Nonempty ↥(U∩V))
  let P := TwoOpen.basedCover U V hu hv cover v
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace V)
  letI : SimplyConnectedSpace (P.E () ()) := inferInstanceAs (SimplyConnectedSpace ↥(U∩V))
  apply Puncture.all_basepoints (into U) (p:=P.center) _ z
  have eqn : P.fromU.toFun = fun k : P.CenterGroup=>onLoops (into U) P.center k := funext (Based.based_refl _ _)
  change Bijective (fun k : P.CenterGroup=>onLoops (into U) P.center k)
  rw [←eqn]
  exact TwoOpen.inclusion_bijective P

/-- The exterior of the compact inner ball is simply connected whenever
the whole ambient manifold is. -/
theorem outer_simply [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (U V : Set Y) (hu : IsOpen U) (hv : IsOpen V) (cover : U∪V=univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace ↥(U∩V)] : SimplyConnectedSpace V := by
  letI : PathConnectedSpace V := connected_piece U V hu hv cover (isConnected_iff_connectedSpace.mpr inferInstance)
  letI : SimplyConnectedSpace ↥(V∩U) := inter_comm U V ▸ inferInstanceAs (SimplyConnectedSpace ↥(U∩V))
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun p γ=>?_⟩
  have bij := glue V U hv hu ((union_comm V U).trans cover) p
  haveI : Subsingleton (Loops V p) := bij.injective.subsingleton
  haveI : Subsingleton (FundamentalGroup V p) := MulOpposite.op_injective.subsingleton
  exact Quotient.exact (congrArg CategoryTheory.End.asHom
    (Subsingleton.elim (FundamentalGroup.fromPath (.mk γ)) (FundamentalGroup.fromPath (.mk (Path.refl p)))))

private def outsideEquiv (F W : Set Y) (off : Disjoint W F) : ↥((Subtype.val : ↥Fᶜ → Y) ⁻¹' W) ≃ₜ W where
  toFun y := ⟨y.val.val,y.property⟩
  invFun y := ⟨⟨y.val,fun f=>off.le_bot ⟨y.property,f⟩⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The second van Kampen computation is made in the actual surface
complement. Only the inside piece loses the surface. -/
theorem twice [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (U V F : Set Y) (hu : IsOpen U) (hv : IsOpen V) (cover : U∪V=univ) (off : Disjoint V F)
    [SimplyConnectedSpace U] [SimplyConnectedSpace ↥(U∩V)]
    [PathConnectedSpace ↥((Subtype.val : ↥Fᶜ → Y) ⁻¹' U)] (z : ↥((Subtype.val : ↥Fᶜ → Y) ⁻¹' U)) :
    Bijective (onLoops (into ((Subtype.val : ↥Fᶜ → Y) ⁻¹' U)) z) := by
  let A := (Subtype.val : ↥Fᶜ → Y) ⁻¹' U
  let C := (Subtype.val : ↥Fᶜ → Y) ⁻¹' V
  letI := outer_simply U V hu hv cover
  letI : SimplyConnectedSpace C := (outsideEquiv F V off).toHomotopyEquiv.simplyConnectedSpace
  letI : SimplyConnectedSpace ↥(A∩C) := (outsideEquiv F (U∩V) (off.mono_left inter_subset_right)).toHomotopyEquiv.simplyConnectedSpace
  have ac : A∪C=univ := by
    ext p
    change p.val∈U∪V ↔ True
    rw [cover]; simp
  exact glue A C (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val) ac z

end EmbeddedSurfaces.Geometry.Rim.History.AmbientShellGroup
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShellGroup.connected_piece
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShellGroup.outer_simply
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShellGroup.twice
