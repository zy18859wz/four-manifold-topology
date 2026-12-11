import SurfaceConcordance.SevenFixedProjection
import SurfaceConcordance.SevenPresented

/-! The fixed concrete projection determines a connected double cover
after any finite sequence of connected sums. We record the pullback
identity of subgroups and compare monodromy on actual protected loops. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology Manifold GraphBuild GraphBuild.Cyclic Band.Family
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [SecondCountableTopology W] [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    {p : ∀ i, P i} {w : W} {L : Subgroup (FundamentalGroup W w)}

local notation "X" => N × Cycle
local notation "o" => (baseN,(0:Cycle))

/-- Comparison with the actual untwisted-bundle cover on the original
factor, together with trivial monodromy on every attached summand. -/
def ExtendsProduct (D : Decomposition W w X o P p L)
    (ψ : FundamentalGroup W w →* Bit) (C : SubgroupCover w ψ.ker) : Prop :=
    ψ.comp D.fillOld.into = productBit ∧
    (∀ i, ψ.comp (D.fillSide i).into = 1) ∧
    (FundamentalGroup.mapOfEq C.projection C.over).range.comap D.fillOld.into =
      (FundamentalGroup.mapOfEq productProjection
        (rfl : productProjection fixedPoint = o)).range ∧
    (∀ i, (D.fillSide i).into.range ≤ (FundamentalGroup.mapOfEq C.projection C.over).range) ∧
    (∀ y, Nat.card ((C.projection : C.Total → W) ⁻¹' {y}) = 2) ∧
    T2Space C.Total ∧ SecondCountableTopology C.Total ∧
    ∃ ch : ChartedSpace (Euc 4) C.Total, letI := ch
      IsManifold (𝓡 4) ∞ C.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ C.projection

theorem extend_product_cover (D : Decomposition W w X o P p L) :
    ∃ (ψ : FundamentalGroup W w →* Bit) (C : SubgroupCover w ψ.ker),
      ExtendsProduct D ψ C := by
  obtain ⟨ψ,old,side⟩ := extend D productBit
  have onto : Function.Surjective ψ := by
    intro y
    obtain ⟨z,hz⟩ := product_onto y
    exact ⟨D.fillOld.into z,(DFunLike.congr_fun old z).trans hz⟩
  obtain ⟨C⟩ := chart_subgroupCover (𝓡 4) w ψ.ker
  refine ⟨ψ,C,old,side,?_,?_,smooth_double ψ onto C⟩
  · rw [C.image_eq,product_character]
    ext z
    change ψ (D.fillOld.into z) = 1 ↔ productBit z = 1
    rw [show ψ (D.fillOld.into z) = productBit z from DFunLike.congr_fun old z]
  · intro i
    rw [C.image_eq]
    rintro _ ⟨z,rfl⟩
    exact DFunLike.congr_fun (side i) z

omit [T2Space W] [ConnectedSpace W] [SecondCountableTopology W] [IsManifold (𝓡 4) ∞ W] in
theorem ExtendsProduct.closes {D : Decomposition W w X o P p L}
    {ψ : FundamentalGroup W w →* Bit} {C : SubgroupCover w ψ.ker}
    (ext : ExtendsProduct D ψ C)
    {j : X → W} {K : Set X} (h : CarriesLoops j K D.fillOld.into)
    (u : Path o o) (v : Path w w) (ac : Across j K u v) :
    C.covering.monodromy (Path.Homotopic.Quotient.mk v) ⟨C.point,C.over⟩ =
      ⟨C.point,C.over⟩ ↔
    product_cover.monodromy (Path.Homotopic.Quotient.mk u) ⟨fixedPoint,rfl⟩ = ⟨fixedPoint,rfl⟩ := by
  rw [fixed_monodromy]
  have hv := h u v (fun t => (ac t).1) (fun t => (ac t).2)
  have hh := fixed_iff C.projection C.covering (x:=w) ⟨C.point,C.over⟩
    (FundamentalGroup.fromPath ⟦v⟧)
  refine hh.trans ?_
  change FundamentalGroup.fromPath ⟦v⟧ ∈ (FundamentalGroup.mapOfEq C.projection C.over).range ↔ _
  rw [C.image_eq,MonoidHom.mem_ker,← hv]
  rw [show ψ (D.fillOld.into (FundamentalGroup.fromPath ⟦u⟧)) = _ from
    DFunLike.congr_fun ext.1 (FundamentalGroup.fromPath ⟦u⟧)]

set_option linter.concreteInstances false
variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ i,S i → X} {g : ∀ i,S i → W}
    [ChartedSpace (Euc 4) X]
    [∀ i,ConnectedSpace (P i)]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,IsManifold (𝓡 4) ∞ (P i)]
    [∀ i,SecondCountableTopology (P i)]

theorem SmoothSequence.extended_cover (p : ∀ i,P i) (seq : SmoothSequence a k P B φ W g)
    (smooth : ∀ i, DiskSmooth (𝓡 4) ((B i).e ()))
    (K : Set X) (cl : IsClosed K) (proper : K ≠ univ)
    (incl : ∀ i y, a i y ∈ K) (mem : o ∈ K) :
    ∃ j : X → W, InjOn j K ∧ (∀ z ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j z) ∧
      (∀ i y, j (a i y) = g i y) ∧
      ∃ (L : Subgroup (FundamentalGroup W (j o))) (D : Decomposition W (j o) X o P p L)
        (ψ : FundamentalGroup W (j o) →* Bit) (C : SubgroupCover (j o) ψ.ker),
        CarriesLoops j K D.fillOld.into ∧ Function.Injective D.fillOld.into ∧
        ExtendsProduct D ψ C := by
  obtain ⟨j,inj,loc,fix,L,D,_,_,_,_,loops,mono⟩ :=
    seq.smooth_factor p smooth K cl proper incl o mem
  obtain ⟨ψ,C,ext⟩ := extend_product_cover D
  exact ⟨j,inj,loc,fix,L,D,ψ,C,loops,mono,ext⟩

end SurfaceConcordance.Sum.Glue.Six
