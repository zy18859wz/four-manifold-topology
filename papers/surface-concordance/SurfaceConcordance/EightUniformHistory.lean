import SurfaceConcordance.EightUniformPull

/-! Separate the data of an actual ambient history from admissibility of
the chosen surfaces. The two descriptions give exactly SmoothSequence. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

/-- The gluing data do not refer to a surface. The last attachment has
index zero, as in SmoothSequence. -/
inductive History (Z : Type) [TopologicalSpace Z] [ChartedSpace (Euc 4) Z] :
    (k : ℕ) → (P : Fin k → Type) → [t : ∀ i,TopologicalSpace (P i)] →
    (∀ i,Disks 4 Unit (P i)) → (Fin k → Rim ≃ₜ Rim) →
    (W : Type) → [t : TopologicalSpace W] → [c : ChartedSpace (Euc 4) W] → Type 1
  | refl {P : Fin 0 → Type} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin 0 → Rim ≃ₜ Rim} :
      History Z 0 P B φ Z
  | attach {k : ℕ} {P : Fin (k+1) → Type} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
      {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ X] [T2Space X]
      [SecondCountableTopology X] [ConnectedSpace X] (o : InteriorOrientation (𝓡 4) X)
      (older : History Z k (fun j => P j.succ) (fun j => B j.succ) (fun j => φ j.succ) X)
      (b : C(Disk,space (𝓡 4) X)) (pos : PositiveInterior (𝓡 4) o b)
      (D : Disks 4 Unit X) (disk : ∀ x,D.e () x = (b x).val)
      (G : Step Y D (B 0) (φ 0)) (j : X → Y)
      (agrees : ∀ x : D.remains, j x.val = G.base x)
      (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) :
      History Z (k+1) P B φ Y

namespace History
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
variable {ι : Type} {S : ι → Type} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]

/-- Each previous surface has the indicated smooth embedding and misses
the next attaching disk. The terminal maps agree pointwise. -/
def Admits (H : History Z k P B φ W) (a : ∀ i,S i → Z) (g : ∀ i,S i → W) : Prop := by
  induction H with
  | refl => exact g = a
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    exact ∃ s : ∀ i,C(S i,space (𝓡 4) X), (∀ i,InteriorEmbedding (𝓡 4) (s i)) ∧
      ih (fun i y => (s i y).val) ∧
      Disjoint (range b) (⋃ i,range (s i)) ∧
      ∀ i y,∃ h : (s i y).val ∈ D.remains, G.base ⟨(s i y).val,h⟩ = g i y

/-- A composite of collapses at precisely the nodes of H. -/
def Retracts (H : History Z k P B φ W) (c : C(W,Z)) : Prop := by
  induction H with
  | refl => exact c = ContinuousMap.id Z
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    exact ∃ (q : C(X,Z)) (r : C(Y,X)), ih q ∧ Pinches G r ∧ c = q.comp r

theorem admits_iff {a : ∀ i,S i → Z} {g : ∀ i,S i → W} :
    SmoothSequence a k P B φ W g ↔ ∃ H : History Z k P B φ W,H.Admits a g := by
  constructor
  · intro seq
    induction seq with
    | refl => exact ⟨.refl,rfl⟩
    | attach o s es prev b pos ds D disk G j agrees smooth g next ih =>
      obtain ⟨h,hp⟩ := ih
      exact ⟨.attach o h b pos D disk G j agrees smooth,s,es,hp,ds,next⟩
  · rintro ⟨H,ad⟩
    induction H with
    | refl =>
      change g = a at ad
      subst g
      exact .refl
    | attach o prev b pos D disk G j agrees smooth ih =>
      obtain ⟨s,es,old,ds,next⟩ := ad
      exact .attach o s es (ih old) b pos ds D disk G j agrees smooth _ next

theorem retracts_exists (H : History Z k P B φ W) [ht : ∀ i,T2Space (P i)]
    [ct : ∀ i,ChartedSpace (Euc 4) (P i)] [st : ∀ i,SecondCountableTopology (P i)] :
    ∃ c : C(W,Z), H.Retracts c := by
  revert ht ct st
  induction H with
  | refl => intro ht ct st; exact ⟨_,rfl⟩
  | attach o prev b pos D disk G j agrees smooth ih =>
    intro ht ct st
    obtain ⟨r,hr⟩ := pinch_exists G
    obtain ⟨q,hq⟩ := ih
    exact ⟨_,q,r,hq,hr,rfl⟩

theorem restores (H : History Z k P B φ W)
    {a : ∀ i,S i → Z} {g : ∀ i,S i → W} {c : C(W,Z)}
    (hc : H.Retracts c) (ha : H.Admits a g) : ∀ i x,c (g i x) = a i x := by
  induction H with
  | refl =>
    change g = a at ha
    change c = ContinuousMap.id Z at hc
    subst g c
    exact fun _ _ => rfl
  | attach o prev b pos D disk G j agrees smooth ih =>
    obtain ⟨q,r,hq,hr,rfl⟩ := hc
    obtain ⟨s,es,h,ds,next⟩ := ha
    intro i x
    obtain ⟨e,k⟩ := next i x
    rw [← k,ContinuousMap.comp_apply,hr.1]
    exact ih hq h i x

end History
end SurfaceConcordance.Sum.Glue.Six
