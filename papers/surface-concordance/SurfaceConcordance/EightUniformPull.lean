import SurfaceConcordance.EightUniformExterior
import SurfaceConcordance.GlueSixTopology

/-! Pinch a new summand to the old disk. Pull back the given cover
along that pinch. Its connectedness is obtained from the retained
old exterior upstairs, independently of all surfaces. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {X Y W E Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace Z]
    {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim ≃ₜ Rim}

def Pinches (G : Step W D T ψ) (r : C(W,X)) : Prop :=
  (∀ x : D.remains, r (G.base x) = x.val) ∧
  ∃ d : C(T.remains,Disk), ∀ y, r (G.limb () y) = D.e () (d y)

theorem pinch_exists [T2Space Y] [ChartedSpace (Euc 4) Y] [SecondCountableTopology Y]
    (G : Step W D T ψ) : ∃ r : C(W,X), Pinches G r := by
  letI := GraphBuild.Stabilize.disk_tietze
  letI := ChartedSpace.locallyCompactSpace (Euc 4) Y
  have emb : IsClosedEmbedding (T.face plain ()) := by
    apply (T.face_cont plain ()).isClosedEmbedding
    intro x y h
    have e : rim x = rim y := T.inj () (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z : Disk => z.val) e)
  let a : C(Rim,Disk) := ⟨rim ∘ ψ,rim_cont.comp ψ.continuous⟩
  obtain ⟨e,agree⟩ := a.exists_extension' emb
  obtain ⟨p,hp,ht⟩ := G.lift (⟨Subtype.val,continuous_subtype_val⟩ : C(D.remains,X))
    (fun _ => (D.e ()).comp e) (fun _ z => congrArg (D.e ()) (congrFun agree z).symm)
  exact ⟨p,hp,e,ht ()⟩

theorem fiber_count (p : C(E,Z)) (c : C(W,Z)) (w : W) :
    Nat.card ((forget p c) ⁻¹' {w}) = Nat.card (p ⁻¹' {c w}) := by
  let forward : ↥((forget p c) ⁻¹' {w}) → ↥(p ⁻¹' {c w}) :=
    fun u => ⟨u.val.val.1,u.val.property.trans (congrArg c u.property)⟩
  let back : ↥(p ⁻¹' {c w}) → ↥((forget p c) ⁻¹' {w}) :=
    fun u => ⟨⟨(u.val,w),u.property⟩,rfl⟩
  exact Nat.card_congr ⟨forward,back,
    fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (show w = u.val.val.2 from
      (show u.val.val.2 = w from u.property).symm))),fun _ => rfl⟩

theorem id_connected [ConnectedSpace E] (p : C(E,Z)) :
    ConnectedSpace (Pull p (ContinuousMap.id Z)) := by
  let f : E → Pull p (ContinuousMap.id Z) := fun e => ⟨(e,p e),rfl⟩
  have c : Continuous f := (continuous_id.prodMk p.continuous).subtype_mk _
  have onto : Function.Surjective f :=
    fun x => ⟨x.val.1,Subtype.ext (Prod.ext rfl x.property)⟩
  letI : Nonempty (Pull p (ContinuousMap.id Z)) := Nonempty.map f inferInstance
  apply connected_criterion
  intro L x y
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact same (L.comp ⟨f,c⟩) u v

theorem pull_connected_step [PathConnectedSpace W]
    {p : C(E,Z)} (cov : IsCoveringMap p) (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2)
    (c : C(X,Z)) [T2Space (Pull p c)] [ConnectedSpace (Pull p c)]
    (G : Step W D T ψ) (closed : IsClosed D.remains)
    {r : C(W,X)} (pin : Pinches G r) : ConnectedSpace (Pull p (c.comp r)) := by
  have fin (x) : Finite ((forget p c) ⁻¹' {x}) :=
    Nat.finite_of_card_ne_zero (by rw [fiber_count,two]; decide)
  let A := (forget p c) ⁻¹' D.remains
  letI : ConnectedSpace A := exterior_connected _ (pull_cover p c cov) fin D closed
  let side : ↥A → D.remains := fun x => ⟨x.val.val.2,x.property⟩
  let F : ↥A → Pull p (c.comp r) := fun x => ⟨(x.val.val.1,G.base (side x)),
    x.val.property.trans (congrArg c (pin.1 (side x)).symm)⟩
  have cs : Continuous side := ((forget p c).continuous.comp continuous_subtype_val).subtype_mk _
  have cf : Continuous F :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (G.left.continuous.comp cs)).subtype_mk _
  letI : Nonempty (Pull p (c.comp r)) := Nonempty.map F inferInstance
  apply connected_criterion
  intro L x y
  let u : ↥A := Classical.arbitrary _
  let q := forget p (c.comp r)
  have hp := pull_cover p (c.comp r) cov
  have sameL (z : Pull p (c.comp r)) : L z = L (F u) := by
    let h := PathConnectedSpace.somePath (q z) (q (F u))
    obtain ⟨H,pr,ini⟩ := hp.exists_path_lifts h z h.source
    have eq : (H 1).val.2 = G.base (side u) := (congrFun pr 1).trans h.target
    let e : Pull p c := ⟨((H 1).val.1,(side u).val),
      (H 1).property.trans (congrArg c ((congrArg r eq).trans (pin.1 _)))⟩
    let v : ↥A := ⟨e,(side u).property⟩
    have ev : H 1 = F v := Subtype.ext (Prod.ext rfl eq)
    exact (congrArg L ini.symm).trans ((same (L.comp H) 0 1).trans
      ((congrArg L ev).trans (same (L.comp ⟨F,cf⟩) v u)))
  exact (sameL x).trans (sameL y).symm

end SurfaceConcordance.Sum.Glue.Six.History
