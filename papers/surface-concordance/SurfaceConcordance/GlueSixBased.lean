import SurfaceConcordance.GlueSixPresentation
import SurfaceConcordance.Corollary63

/-! The based map of every protected surface into the original and final
manifolds. The actual filled inclusion realizes the factor homomorphism. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


section
variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

theorem through (i : C(X,Y)) (h : C(S,X)) (v : S) {x : X} (e : h v = x)
    (f : C(S,Y)) (eq : i.comp h = f) (b : Path (f v) (i x))
    (hb : b.toContinuousMap = ContinuousMap.const I (f v)) (u : FundamentalGroup S v) :
    surfaceHom i x b (FundamentalGroup.mapOfEq h e u) =
      surfaceHom f v (Path.refl (f v)) u := by
  subst x
  subst f
  have re : b = Path.refl ((i.comp h) v) := by
    apply Path.ext
    exact congrArg (fun p : C(I,Y) => (p : I → Y)) hb
  have he : FundamentalGroup.mapOfEq h (rfl : h v = h v) = FundamentalGroup.map h v := by
    ext w
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [he,re]
  exact change_comp i h v _ u
end

section
variable {k : ℕ} {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i,TopologicalSpace (P i)] {p : ∀ i,P i}
    {S : Type*} [TopologicalSpace S] (a : C(S,Z)) (g : C(S,W)) (v : S)
    {K : Subgroup (FundamentalGroup W (g v))}
    (M : Decomposition W (g v) Z (a v) P p K)
    (pt : M.old.v.val = g v)
    (ac : M.old.access.toContinuousMap = ContinuousMap.const I (g v))
    (bc : M.fillOld.access.toContinuousMap = ContinuousMap.const I (a v))
    (recov : ∀ y,∃ h : g y ∈ M.old.U,M.fillOld.j ⟨g y,h⟩ = a y)

include pt ac bc recov in
theorem protected_hom [T2Space Z] :
    surfaceHom g v (Path.refl (g v)) =
      M.fillOld.into.comp (surfaceHom a v (Path.refl (a v))) := by
  choose h hv using recov
  let u : C(S,M.old.U) := ⟨fun y => ⟨g y,h y⟩,g.continuous.subtype_mk _⟩
  have e : u v = M.old.v := Subtype.ext pt.symm
  have eq : M.fillOld.j.comp u = a := ContinuousMap.ext hv
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply,← through M.fillOld.j u v e a eq M.fillOld.access bc]
  exact (through (Sum.inclusion M.old.U) u v e g rfl M.old.access ac x).symm.trans
    (M.fillOld.into_apply (FundamentalGroup.mapOfEq u e x)).symm

include pt ac bc recov in
theorem protected_pi [T2Space Z] [∀ i,T2Space (P i)]
    (pi : Function.Injective (surfaceHom a v (Path.refl (a v)))) :
    Function.Injective (surfaceHom g v (Path.refl (g v))) ∧
      surfaceImage g v (Path.refl (g v)) ≤ K := by
  have eq := protected_hom a g v M pt ac bc recov
  unfold surfaceImage
  rw [eq]
  refine ⟨(M.fillOld.into_injective M.inj_old).comp pi,?_⟩
  rintro _ ⟨x,rfl⟩
  exact le_of_eq (M.fillOld.into_range.trans M.marked) ⟨_,rfl⟩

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
variable (ca : Continuous (a r)) (cg : Continuous (g r))

include J JZ seq smooth in
theorem Sequence.based (pi : Function.Injective
    (surfaceHom (⟨a r,ca⟩ : C(S r,Z)) v (Path.refl (a r v)))) :
    ∃ (K : Subgroup (FundamentalGroup W (g r v)))
      (M : Decomposition W (g r v) Z (a r v) P p K),
      (∀ i y,∃ h : g i y ∈ M.old.U,M.fillOld.j ⟨g i y,h⟩ = a i y) ∧
      surfaceHom (⟨g r,cg⟩ : C(S r,W)) v (Path.refl (g r v)) =
        M.fillOld.into.comp (surfaceHom (⟨a r,ca⟩ : C(S r,Z)) v (Path.refl (a r v))) ∧
      Function.Injective (surfaceHom (⟨g r,cg⟩ : C(S r,W)) v (Path.refl (g r v))) ∧
      surfaceImage (⟨g r,cg⟩ : C(S r,W)) v (Path.refl (g r v)) ≤ K := by
  obtain ⟨K,M,pt,ac,bc,h⟩ := seq.presentation J JZ p smooth r v
  exact ⟨K,M,h,protected_hom ⟨a r,ca⟩ ⟨g r,cg⟩ v M pt ac bc (h r),
    protected_pi ⟨a r,ca⟩ ⟨g r,cg⟩ v M pt ac bc (h r) pi⟩

end SurfaceConcordance.Sum.Glue.Six
