import SurfaceConcordance.GlueSixCover

/-! One cover selected before the loops, surface groups, genera or indices.
The action on the full base fiber is multiplication by the extended character. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

section

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem action (χ : FundamentalGroup X x →* Bit) (onto : Function.Surjective χ)
    (C : SubgroupCover x χ.ker) :
    ∃ b : ((C.projection : C.Total → X) ⁻¹' {x}) ≃ Bit,
      ∀ g e,b (C.covering.monodromyPerm x g e) = χ g * b e := by
  let a : (C.projection : C.Total → X) ⁻¹' {x} := ⟨C.point,C.over⟩
  obtain ⟨b,hb⟩ := colors C.projection C.covering a χ onto C.image_eq
  refine ⟨b,fun g e => ?_⟩
  obtain ⟨f,rfl⟩ := orbit_surjective C.projection C.covering a e
  have h := hb (g * f)
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,← hb f] at h
  exact h

end

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
variable {k : ℕ} {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ i,S i → Z} {g : ∀ i,S i → W}
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [∀ i,T2Space (P i)] [∀ i,ConnectedSpace (P i)]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W]
    (JZ : ModelWithCorners ℝ (Euc 4) HZ) [ChartedSpace HZ Z]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,IsManifold (𝓡 4) ∞ (P i)]
    [∀ i,SecondCountableTopology (P i)] (p : ∀ i,P i)
    (seq : Sequence a k P B φ W g)
    (smooth : ∀ i, DiskSmooth (𝓡 4) ((B i).e ())) (r : ι) (v : S r)

include J JZ seq smooth in
theorem Sequence.double [ConnectedSpace W] (ca : Continuous (a r)) (cg : Continuous (g r))
    (χ : FundamentalGroup Z (a r v) →* Bit) (onto : Function.Surjective χ) :
    ∃ (K : Subgroup (FundamentalGroup W (g r v)))
      (D : Decomposition W (g r v) Z (a r v) P p K)
      (ψ : FundamentalGroup W (g r v) →* Bit)
      (C : SubgroupCover (g r v) ψ.ker)
      (b : ((C.projection : C.Total → W) ⁻¹' {g r v}) ≃ Bit),
      (∀ i y,∃ h : g i y ∈ D.old.U,D.fillOld.j ⟨g i y,h⟩ = a i y) ∧
      ψ.comp D.fillOld.into = χ ∧ (∀ i, ψ.comp (D.fillSide i).into = 1) ∧
      ψ.comp (surfaceHom (⟨g r,cg⟩ : C(S r,W)) v (Path.refl (g r v))) =
        χ.comp (surfaceHom (⟨a r,ca⟩ : C(S r,Z)) v (Path.refl (a r v))) ∧
      (∀ y : W,Nat.card ((C.projection : C.Total → W) ⁻¹' {y}) = 2) ∧
      (∀ u e,b (C.covering.monodromyPerm (g r v) (D.fillOld.into u) e) = χ u * b e) ∧
      ∀ u,χ u = oddBit → ∀ e,C.covering.monodromyPerm (g r v) (D.fillOld.into u) e ≠ e := by
  let _ := chart_pathConnected (M:=W) J
  obtain ⟨K,D,ψ,h,old,new,f⟩ := seq.character J JZ p smooth r v ca cg χ
  have extension (u) : ψ (D.fillOld.into u) = χ u := DFunLike.congr_fun old u
  have surj : Function.Surjective ψ := by
    intro y
    obtain ⟨u,rfl⟩ := onto y
    exact ⟨D.fillOld.into u,extension u⟩
  obtain ⟨C⟩ := chart_subgroupCover J (g r v) ψ.ker
  obtain ⟨b,hb⟩ := action ψ surj C
  refine ⟨K,D,ψ,C,b,h,old,new,f,two_fibers ψ surj C,fun u e => ?_,fun u hu e eq => ?_⟩
  · rw [hb,extension]
  · have bad := hb (D.fillOld.into u) e
    rw [eq,extension,hu] at bad
    exact odd_ne (mul_right_cancel (bad.symm.trans (one_mul _).symm))

end SurfaceConcordance.Sum.Glue.Six
