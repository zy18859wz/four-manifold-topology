import SurfaceConcordance.SevenHistory
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {k : ℕ} {W Z Y : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y]
    {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
    {A : Disks 4 (Fin k) Z} {D : Disks 4 Unit W}
variable [ChartedSpace (Euc 4) Z] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Z}
def Safe {l : ℕ} {R : Fin l → Type u} [∀ i,TopologicalSpace (R i)]
    {T : ∀ i, Disks 4 Unit (R i)} {ψ : Fin l → Rim ≃ₜ Rim}
    {A : Disks 4 (Fin l) Z} (F : ClosedSum W A T ψ) (K : Set Z) (p : Z → W) : Prop :=
  ∀ z ∈ K, (∀ i x, A.e i x ≠ z) ∧ (∃ h : z ∈ A.remains, F.base ⟨z,h⟩ = p z) ∧
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ p z

theorem advance {F : Old W A B φ} {p : Z → W}
    (safe : Safe F K p) (m : Diffeomorph (𝓡 4) (𝓡 4) W W ∞)
    (C : New A) (al : Aligned F m.toHomeomorph D C)
    (fresh : ∀ x, C.disk x ∉ K)
    (G : Step Y D (B 0) (φ 0)) (j : W → Y)
    (agrees : ∀ x : D.remains, j x.val = G.base x)
    (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) :
    Safe (al.join G) K (j ∘ m ∘ p) := by
  intro z hz
  obtain ⟨off,⟨h,e⟩,sm⟩ := safe z hz
  have gap (x) : C.disk x ≠ z := fun eq => fresh x (eq.symm ▸ hz)
  have hn : z ∈ C.more.remains := C.mem.mpr ⟨h,fun x _ => gap x⟩
  have free : m (p z) ∉ range (D.e ()) := by
    rintro ⟨x,hx⟩
    have eq : F.base (C.asOld x) = F.base ⟨z,h⟩ :=
      m.injective (((al x).trans hx).trans (congrArg m e.symm))
    exact gap x (congrArg Subtype.val (F.left.injective eq))
  refine ⟨?_,⟨hn,?_⟩,(sm.comp (K:=𝓡 4) (P:=W) (m.isLocalDiffeomorph _)).comp (K:=𝓡 4) (P:=Y) (smooth _ free)⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact gap
    | succ n => exact off n
  · let x := al.toBase ⟨z,hn⟩
    exact (agrees x).symm.trans (congrArg j (congrArg m e))


end SurfaceConcordance.Sum.Glue.Six
