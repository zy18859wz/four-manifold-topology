import SurfaceConcordance.GlueSixBased
import SurfaceConcordance.GraphBuildDetector

/-! A single sign character, trivial on every newly attached factor.
The factor maps here are based maps through the actual punctured manifolds. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Monoid.CoprodI

abbrev Bit := Multiplicative (ZMod 2)
def oddBit : Bit := Multiplicative.ofAdd (1 : ZMod 2)

theorem odd_ne : oddBit ≠ 1 := by decide

def reflection : DihedralGroup 0 →* Bit where
  toFun
    | .r _ => 1
    | .sr _ => oddBit
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> simp [oddBit] <;> rfl

open GraphBuild in
theorem detects : (∀ n,reflection (detector (coreN n)) = oddBit) ∧
    thickGroup ≤ (reflection.comp detector).ker := by
  constructor
  · intro n
    rw [detector_core]
    rfl
  · intro x hx
    change reflection (detector x) = 1
    rw [show detector x = 1 from thick_kernel hx,map_one]

section
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
  [T2Space Z] {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u}
  [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] {p : ∀ i, P i}
  {K : Subgroup (FundamentalGroup W w)} (D : Decomposition W w Z z P p K)

theorem extend {T : Type*} [Group T] (χ : FundamentalGroup Z z →* T) :
    ∃ ψ : FundamentalGroup W w →* T,
      ψ.comp D.fillOld.into = χ ∧ ∀ i, ψ.comp (D.fillSide i).into = 1 := by
  let a : ∀ i,groups z p i →* T
    | none => χ
    | some _ => 1
  obtain ⟨e,he⟩ := D.free_product
  let ψ := (Monoid.CoprodI.lift a).comp e.symm.toMonoidHom
  have h (i) (g : groups z p i) : ψ (D.into i g) = a i g := by
    rw [← he]
    change Monoid.CoprodI.lift a (e.symm (e _)) = _
    rw [MulEquiv.symm_apply_apply]
    exact lift_of a _
  exact ⟨ψ,MonoidHom.ext (h none),fun i => MonoidHom.ext (h (some i))⟩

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
theorem Sequence.character (ca : Continuous (a r)) (cg : Continuous (g r))
    (χ : FundamentalGroup Z (a r v) →* Bit) :
    ∃ (K : Subgroup (FundamentalGroup W (g r v)))
      (D : Decomposition W (g r v) Z (a r v) P p K)
      (ψ : FundamentalGroup W (g r v) →* Bit),
      (∀ i y,∃ h : g i y ∈ D.old.U,D.fillOld.j ⟨g i y,h⟩ = a i y) ∧
      ψ.comp D.fillOld.into = χ ∧ (∀ i, ψ.comp (D.fillSide i).into = 1) ∧
      ψ.comp (surfaceHom (⟨g r,cg⟩ : C(S r,W)) v (Path.refl (g r v))) =
        χ.comp (surfaceHom (⟨a r,ca⟩ : C(S r,Z)) v (Path.refl (a r v))) := by
  obtain ⟨K,D,pt,ac,bc,h⟩ := seq.presentation J JZ p smooth r v
  obtain ⟨ψ,old,new⟩ := extend D χ
  refine ⟨K,D,ψ,h,old,new,?_⟩
  exact (congrArg (fun f => ψ.comp f)
    (protected_hom ⟨a r,ca⟩ ⟨g r,cg⟩ v D pt ac bc (h r))).trans
      (congrArg (fun f => f.comp (surfaceHom (⟨a r,ca⟩ : C(S r,Z)) v (Path.refl (a r v)))) old)

end SurfaceConcordance.Sum.Glue.Six
