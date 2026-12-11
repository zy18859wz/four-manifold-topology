import SurfaceConcordance.Theorem61
import SurfaceConcordance.InsertAll

/-! Sphere counts in the original covering of W. The ordered double
locus is unchanged by the embedding of the interior. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric Sphere SpatialCount CircleCount
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {U K : Set W} (D : Push U K) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (w : E) (hw : p w ∈ U)
    {T : Type} [TopologicalSpace T] (a : C(T,U × I))

def full : C(T,W × I) :=
  ⟨fun z => ((a z).1.val,(a z).2),a.continuous.fst.subtype_val.prodMk a.continuous.snd⟩

theorem coincidence (x y : T) : a x = a y ↔ full a x = full a y :=
  ⟨fun h => congrArg (fun z : U × I => (z.1.val,z.2)) h,
    fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun t : W × I => t.2) h)⟩

def pairs : OrderedDouble a ≃ₜ OrderedDouble (full a) :=
  (Homeomorph.refl (T × T)).subtype (fun z => and_congr_right fun _ => coincidence a z.1 z.2)

def sphereInclusion : Inclusion a (full a) where
  pair := pairs a
  embedding := (pairs a).isEmbedding
  clopen := by rw [(pairs a).surjective.range_eq]; exact isClopen_univ
  swap := fun _ => rfl

variable [T2Space W] [PathConnectedSpace E] [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U]
    [SecondCountableTopology U] [ConnectedSpace U] (o : OrientedAtlas 4 U)
    [ChartedSpace (Euc 3) T] [IsManifold (𝓡 3) ∞ T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T] [SimplyConnectedSpace T]
    (c : Sphere.Chart T) (sc : SmoothChart c) (L : C(T,E))
    (hL : ∀ z, p (L z) = (a z).1.val) (pole : L c.pole = w) (h : Regular a)

include h in
theorem full_lc [T2Space E] : LocallyConnectedSpace (Different (full a) L) := by
  have eq : Different (full a) L = Different a L :=
    Set.ext fun z => and_congr (coincidence a z.1 z.2).symm Iff.rfl
  rw [eq]
  exact sphere_lc a h L

def sphereCount (h : Regular a) : ObstructionVector (pointedSubgroup p w) := by
  let _ := covered_hausdorff hp
  let _ := full_lc a L h
  exact qGeneric p w (full a) L hL hp

theorem class_map {x : U} (b : C(T,U)) (eq : b c.pole = x) :
    threeChange (incl U) D.equivalence x (.refl x.val) (atPole c b eq) =
    atPole c ((incl U).comp b) (congrArg Subtype.val eq) := by
  subst x
  let A := cubeLoop c b
  let B := cubeLoop c ((incl U).comp b)
  apply ((External.pi_three_equiv (incl U) D.equivalence (b c.pole) (.refl _)).choose_spec A B).mpr
  exact ⟨ContinuousMap.Homotopy.refl B.val,fun _ z hz => B.property z hz⟩

theorem at_constant {X : Type*} [TopologicalSpace X] {x : X} (b : C(T,X))
    (e : b c.pole = x) (γ : Path x (b c.pole)) (con : ∀ t, γ t = x) :
    moveClass γ (atPole c b e) = atPole c b rfl := by
  subst x
  have eq : γ = Path.refl (b c.pole) := Path.ext (funext con)
  subst γ
  let B := cubeLoop c b
  exact ((External.transport_three (.refl (b c.pole))).choose_spec _ B).mpr
    ⟨B,rfl,ContinuousMap.Homotopy.refl B.val,fun _ z hz => B.property z hz⟩

include sc pole in
theorem based_count :
    mH o D.equivalence hw (pointedSubgroup p w)
        (atPole c (ContinuousMap.fst.comp (full a)) ((hL c.pole).symm.trans (congrArg p pole))) =
      sphereCount p hp w a L hL h := by
  let _ := covered_hausdorff hp
  let _ := (D.lift p hp).equivalence.connected
  let u : pre U p := ⟨w,hw⟩
  let q := proj U p
  let hq : IsCoveringMap (q : pre U p → U) := hp.restrictPreimage U
  let R : C(T,pre U p) := ⟨fun z => ⟨L z,show p (L z) ∈ U by rw [hL]; exact (a z).1.property⟩,
    L.continuous.subtype_mk _⟩
  have hr (z : T) : q (R z) = (a z).1 := Subtype.ext (hL z)
  have pt : (a c.pole).1 = q u := Subtype.ext ((hL c.pole).symm.trans (congrArg p pole))
  let γ : Path u (R c.pole) := (Path.refl u).cast rfl (Subtype.ext pole)
  let α := atPole c (ContinuousMap.fst.comp a) pt
  have eq : Sphere.mH o q u α = parity a q u R h hq hr :=
    mH_eq_generic o q u hq c sc a R hr γ α h (at_constant c (ContinuousMap.fst.comp a) pt ((γ.map q.continuous).cast rfl (hr c.pole).symm) (fun _ => rfl))
  have trans :
      pushVector D p hp w u (.refl w) (Sphere.mH o q u α) =
        mH o D.equivalence hw (pointedSubgroup p w)
          (threeChange (incl U) D.equivalence (q u) (.refl (p w)) α) := by
    unfold mH ambientMu
    simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
    have law : (threeChange (incl U) D.equivalence ⟨p w,hw⟩ (.refl (p w))).symm
        (threeChange (incl U) D.equivalence (q u) (.refl (p w)) α) = α :=
      (threeChange (incl U) D.equivalence (q u) (.refl (p w))).symm_apply_apply α
    rw [law]
    exact Relabel.transfer_map _ (membership D p hp w u (.refl w)) ((External.ordinary_sphere_mu o (q u)).choose α)
  refine (congrArg (mH o D.equivalence hw (pointedSubgroup p w))
    (class_map D c (ContinuousMap.fst.comp a) pt).symm).trans (trans.symm.trans ?_)
  rw [eq]
  let _ := sphere_lc a h R
  let _ := full_lc a L h
  let _ := finite_crossed q u a R hr hq
  let _ := finite_crossed p w (full a) L hL hp
  exact Relabel.count (change D p w u (.refl w)) (membership D p hp w u (.refl w))
    (sphereInclusion a) (mapLabel q u a R hr) (mapLabel p w (full a) L hL)
    (fun z => (pair D p hp w u (.refl w) _ _ (spatialEq q a R hr z)).symm) (pairs a).surjective

end SurfaceConcordance.Interior
