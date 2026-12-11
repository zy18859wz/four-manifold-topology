import SurfaceConcordance.CellRange

/-! The ambient sphere homomorphism and the equality of its range
with the image of the actual mapping-space fundamental group. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric CategoryTheory
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
    {U : Set W} {f : C(S,U)} (D : Push U (range ((incl U).comp f)))
    (p : C(E,W)) (hp : IsCoveringMap (p : E → W)) (w : E) (hw : p w ∈ U)
    (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f)

theorem map_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (he : IsEquivalence i) (x : X) : Function.Bijective (FundamentalGroup.map i x) := by
  have eq : surfaceHom i x (Path.refl (i x)) = FundamentalGroup.map i x := by
    ext a
    change 𝟙 (FundamentalGroupoid.mk (i x)) ≫ (FundamentalGroup.map i x a).asHom ≫
      inv (𝟙 (FundamentalGroupoid.mk (i x))) = _
    simp
  rw [← eq]
  exact External.pi_one_equiv _ he _ _

include D hp in
theorem restricted_bijective (v : S) (bij : Function.Bijective (FundamentalGroup.map F v)) :
    Function.Bijective (FundamentalGroup.map (restricted p F hf) v) := by
  let R := restricted p F hf
  let j := incl (pre U p)
  have h := map_bijective j (D.lift p hp).equivalence (R v)
  apply (Function.Bijective.of_comp_iff' h _).mp
  have eq : FundamentalGroup.map j (R v) ∘ FundamentalGroup.map R v =
      (FundamentalGroup.map F v : FundamentalGroup S v → _) :=
    funext fun a => (Qiao.map_comp R j v a).symm
  rw [eq]
  exact bij

variable [T2Space W] [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U]
    [SecondCountableTopology U] [ConnectedSpace U] (o : OrientedAtlas 4 U)

/-- Compute in the spatial interior and transport on the actual based
groups, using the same constant access path in both dimensions. -/
def ambientMu (he : IsEquivalence (incl U)) {x : W} (hx : x ∈ U) :
    PiThree W x →+ (FundamentalGroup W x →₀ ZMod 2) :=
  let a : U := ⟨x,hx⟩
  let e := groupChange (incl U) he a (Path.refl x)
  let t := threeChange (incl U) he a (Path.refl x)
  (Finsupp.mapDomain.addMonoidHom e).comp
    ((External.ordinary_sphere_mu o a).choose.comp t.symm.toAddMonoidHom)

def mH (he : IsEquivalence (incl U)) {x : W} (hx : x ∈ U) (H : Subgroup (FundamentalGroup W x)) :
    PiThree W x →+ ObstructionVector H := (Sphere.transfer H).comp (ambientMu o he hx)

theorem transported (α : PiThree U ⟨p w,hw⟩) :
    pushVector D p hp w ⟨w,hw⟩ (.refl w) (Sphere.mH o (proj U p) ⟨w,hw⟩ α) =
      mH o D.equivalence hw (pointedSubgroup p w)
        (threeChange (incl U) D.equivalence ⟨p w,hw⟩ (Path.refl (p w)) α) := by
  unfold mH ambientMu
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  rw [(threeChange (incl U) D.equivalence (⟨p w,hw⟩ : U) (Path.refl (p w))).symm_apply_apply α]
  exact Relabel.transfer_map (change D p w ⟨w,hw⟩ (.refl w))
    (membership D p hp w ⟨w,hw⟩ (.refl w)) ((External.ordinary_sphere_mu o (proj U p ⟨w,hw⟩)).choose α)

variable [PathConnectedSpace E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

theorem localization {v : S} {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (bij : Function.Bijective (FundamentalGroup.map F v))
    (coh : H1Vanishing (Cell.coeff f v)) :
    (ambientTheta D p hp w hw F hf ef).range = (mH o D.equivalence hw (pointedSubgroup p w)).range := by
  let _ := (D.lift p hp).equivalence.connected
  let R := restricted p F hf
  let u : pre U p := ⟨w,hw⟩
  let q := proj U p
  let t := threeChange (incl U) D.equivalence (q u) (Path.refl (p w))
  let drop := loops (D.lift p hp) F R (fun _ => rfl) (based_fixed p F hf)
  let θ := thetaLift q u (hp.restrictPreimage U) R (restricted_eq p F hf) ef.isEmbedding.injective ef.contMDiff
  let e := pushVector D p hp w u (.refl w)
  have eq : θ.range = (Sphere.mH o q u).range := localization_lift o q u (hp.restrictPreimage U)
    R (restricted_eq p F hf) ef hg genus (restricted_bijective D p hp F hf v bij) coh
  ext a
  constructor
  · rintro ⟨k,rfl⟩
    have h : θ (drop k) ∈ (Sphere.mH o q u).range := eq ▸ (show θ (drop k) ∈ θ.range from ⟨_,rfl⟩)
    obtain ⟨α,hα⟩ := h
    exact ⟨t α,(transported D p hp w hw o α).symm.trans (congrArg e hα)⟩
  · rintro ⟨β,rfl⟩
    obtain ⟨α,rfl⟩ := t.surjective β
    have h : Sphere.mH o q u α ∈ θ.range := by rw [eq]; exact ⟨_,rfl⟩
    obtain ⟨k,hk⟩ := h
    obtain ⟨k',rfl⟩ := (show Function.Surjective drop from loops_onto _ _ _ _ _) k
    exact ⟨k',(congrArg e hk).trans (transported D p hp w hw o α)⟩

end SurfaceConcordance.Interior
