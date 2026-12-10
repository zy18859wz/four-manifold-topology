import IXSilverPuncturedTube

/-! The physical angular meridian of every compact tubular knot exterior
generates its integral first homology. No signed-abelianization hypotheses
remain in the geometric Silver–Whitten realization law. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open RimIncidence SeifertGeometry Kleinian
namespace PuncturedTube
variable {K : ClassicalKnot} (T : ProductTube K.val) (q : StandardSphere 1)

private def Full {Y : Type} [TopologicalSpace Y] (f : C(Circle,Y)) :=
  Bijective (Group.Abelianization.map (onLoops f 1))

private theorem ab_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    Group.Abelianization.map (onLoops (g.comp f) x)=
    (Group.Abelianization.map (onLoops g (f x))).comp (Group.Abelianization.map (onLoops f x)) := by
  apply Group.Abelianization.hom_ext
  exact MonoidHom.ext fun k => congrArg Group.Abelianization.of (onLoops_comp ..)

private def fromCircle (p : P q) : C(Circle,OpenComplement K.val) :=
  (complement (K:=K) q).toHomotopyEquiv.toFun.comp
    ((ContinuousMap.inclusion (inter_subset_left : W T q⊆U (K:=K) q)).comp (circle T q p))

private theorem full_circle (p : P q) : Full (fromCircle T q p) := by
  let x := circle T q p 1
  let := contract (K.val q)
  let := tube_contract T q
  let := overlap_connected T q
  let := ClassicalSupply.complement_connected K
  let := (complement (K:=K) q).symm.pathConnectedSpace
  have hU : IsOpen (U (K:=K) q) := (isCompact_range K.property.isEmbedding.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
  have h := TubeCover.ab_bijective hU (tube_embedding T q).isOpen_range (cover T q) x
  let inc := ContinuousMap.inclusion (inter_subset_left : W T q⊆U (K:=K) q)
  let a := MulEquiv.ofBijective (onLoops (circle T q p) 1) (circle_bijective T q p)
  let b := loopEquiv (complement (K:=K) q).toHomotopyEquiv (inc x)
  unfold Full fromCircle
  rw [ab_comp,ab_comp]
  exact b.abelianizationCongr.bijective.comp (h.comp a.abelianizationCongr.bijective)

private theorem compact_full (B : Compact.Tube K) : Full (Compact.fiber B) := by
  let x := B.along 0
  let q := -x
  let p : P q := ⟨x,ne_neg_of_mem_unit_sphere ℝ x⟩
  have eq : B.product.includeExterior.comp (Compact.fiber B)=fromCircle B.product q p := by
    ext z : 1
    apply Subtype.ext
    exact (circle_val B.product q p z).symm
  have h : Full (B.product.includeExterior.comp (Compact.fiber B)) := eq ▸ full_circle B.product q p
  let e := Compact.inclusion B
  unfold Full at h ⊢
  rw [ab_comp] at h
  change Bijective (e.abelianizationCongr ∘ Group.Abelianization.map (onLoops (Compact.fiber B) 1)) at h
  refine ⟨fun _ _ he => h.1 (congrArg e.abelianizationCongr he),fun z => ?_⟩
  obtain ⟨y,hy⟩ := h.2 (e.abelianizationCongr z)
  exact ⟨y,e.abelianizationCongr.injective hy⟩

/-- Integral homology of the compact exterior, with its actual boundary
fiber loop representing +1. -/
theorem primitive (B : Compact.Tube K) : Compact.Primitive B := by
  let f := Compact.fiber B
  let a := MulEquiv.ofBijective (Group.Abelianization.map (onLoops f 1)) (compact_full B)
  let b := (winding (1:Circle)).abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  let c := a.symm.trans b
  let d := (MulEquiv.inv' (FundamentalGroup B.product.exterior (f 1))).abelianizationCongr
  refine ⟨(d.trans c).trans (MulEquiv.inv Zc),?_⟩
  let t := toLoop (.mk Rim.Cutoff.turn)
  have ht : c (Group.Abelianization.of (onLoops f 1 t))=.ofAdd 1 := by
    change b (a.symm (a (Group.Abelianization.of t)))=_
    rw [a.symm_apply_apply]
    exact Rim.Cutoff.winding_turn
  change (c (Group.Abelianization.of (onLoops f 1 t)⁻¹))⁻¹=_
  rw [map_inv,map_inv,inv_inv,ht]
end PuncturedTube

/-- Classical realization on the two compact exteriors, with the
geometric invariant and a large-volume hyperbolic interior. No choice
of abelianization or cyclic cover is requested. -/
def GeometricRealization (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (T : Compact.Tube L) (S : Compact.Tube K)
    (Γ : Subgroup PSL(2,ℂ)), IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ interior T.product.exterior) ∧ RegionAbove M Γ n ∧
      Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S)

theorem compact_of_geometric (M : ProjectiveChart) (h : GeometricRealization M) : CompactRealization M := by
  intro K n
  obtain ⟨L,T,S,Γ,tf,pr,E,r,e⟩ := h K n
  exact ⟨L,T,S,Γ,tf,pr,E,r,PuncturedTube.primitive T,PuncturedTube.primitive S,e⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.primitive
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.GeometricRealization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.compact_of_geometric
