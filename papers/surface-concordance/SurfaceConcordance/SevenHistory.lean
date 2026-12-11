import SurfaceConcordance.SevenFree
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι : Type*} {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z] (a : ∀ i,S i → Z)

/-- The smooth form of Six.Sequence records the old-side inclusion
on the open exterior at each gluing. The auxiliary motion, and the
eventual protected neighbourhood in Z, are not data here. -/
inductive SmoothSequence :
    (k : ℕ) → (P : Fin k → Type u) → [t : ∀ i,TopologicalSpace (P i)] →
    (∀ i,Disks 4 Unit (P i)) → (Fin k → Rim ≃ₜ Rim) →
    (W : Type u) → [t : TopologicalSpace W] → [c : ChartedSpace (Euc 4) W] → (∀ i,S i → W) → Prop
  | refl {P : Fin 0 → Type u} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin 0 → Rim ≃ₜ Rim} :
      SmoothSequence 0 P B φ Z a
  | attach {k : ℕ} {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
      {W Y : Type u} [TopologicalSpace W] [TopologicalSpace Y]
      [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W]
      [ConnectedSpace W] (o : InteriorOrientation (𝓡 4) W)
      (s : ∀ i,C(S i,space (𝓡 4) W)) (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))
      (older : SmoothSequence k (fun j => P j.succ) (fun j => B j.succ)
        (fun j => φ j.succ) W (fun i y => (s i y).val))
      (b : C(Disk,space (𝓡 4) W)) (pos : PositiveInterior (𝓡 4) o b)
      (ds : Disjoint (range b) (⋃ i,range (s i)))
      (D : Disks 4 Unit W) (disk : ∀ x,D.e () x = (b x).val)
      (G : Step Y D (B 0) (φ 0)) (j : W → Y)
      (agrees : ∀ x : D.remains, j x.val = G.base x)
      (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
      (g : ∀ i,S i → Y)
      (next : ∀ i y, ∃ h : (s i y).val ∈ D.remains, G.base ⟨(s i y).val,h⟩ = g i y) :
      SmoothSequence (k+1) P B φ Y g


variable {k : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    {P : Fin k → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim} {g : ∀ i,S i → W}

theorem SmoothSequence.forget (seq : SmoothSequence a k P B φ W g) :
    Sequence a k P B φ W g := by
  induction seq with
  | refl => exact .refl
  | attach o s es prev b pos ds D disk G j agrees smooth g next ih =>
    exact .attach (𝓡 4) o s es ih b pos ds D disk G g next

end SurfaceConcordance.Sum.Glue.Six
