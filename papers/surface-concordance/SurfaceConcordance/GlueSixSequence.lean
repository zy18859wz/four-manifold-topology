import SurfaceConcordance.GlueSixMotion

/-! Finite sequences of actual one-ball sums, with a fixed collection of
protected surfaces. The next summing disk is unconstrained by earlier seams.
The index zero names the most recently added summand. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


open SmoothInterior
variable {ι : Type*} {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    {Z : Type u} [TopologicalSpace Z] (a : ∀ i,S i → Z)

/-- An iterated gluing is given by its history of actual attachments.
Each attachment carries the prescribed surface maps pointwise. Orientations
and smoothness are needed in each intermediate ambient to move the next disk.
There are no restrictions on how the disk meets any of the previous seams. -/
inductive Sequence :
    (k : ℕ) → (P : Fin k → Type u) → [t : ∀ i,TopologicalSpace (P i)] →
    (∀ i,Disks 4 Unit (P i)) → (Fin k → Rim ≃ₜ Rim) →
    (W : Type u) → [t : TopologicalSpace W] → (∀ i,S i → W) → Prop
  | refl {P : Fin 0 → Type u} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin 0 → Rim ≃ₜ Rim} :
      Sequence 0 P B φ Z a
  | attach {k : ℕ} {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
      {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
      {W Y : Type u} [TopologicalSpace W] [TopologicalSpace Y]
      {H : Type} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
      [ChartedSpace H W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W]
      [ConnectedSpace W] (o : InteriorOrientation J W)
      (s : ∀ i,C(S i,space J W)) (es : ∀ i,InteriorEmbedding J (s i))
      (older : Sequence k (fun j => P j.succ) (fun j => B j.succ)
        (fun j => φ j.succ) W (fun i y => (s i y).val))
      (b : C(Disk,space J W)) (pos : PositiveInterior J o b)
      (ds : Disjoint (range b) (⋃ i,range (s i)))
      (D : Disks 4 Unit W) (disk : ∀ x,D.e () x = (b x).val)
      (G : Step Y D (B 0) (φ 0)) (g : ∀ i,S i → Y)
      (next : ∀ i y, ∃ h : (s i y).val ∈ D.remains, G.base ⟨(s i y).val,h⟩ = g i y) :
      Sequence (k+1) P B φ Y g

variable {k : ℕ} {W : Type u} [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim} {g : ∀ i,S i → W}

def Protects {A : Disks 4 (Fin k) Z} (F : ClosedSum W A B φ) (g : ∀ i,S i → W) : Prop :=
  ∀ i y, (∀ n x,A.e n x ≠ a i y) ∧ ∃ h : a i y ∈ A.remains, F.base ⟨a i y,h⟩ = g i y

def empty (Z : Type u) [TopologicalSpace Z] : Disks 4 (Fin 0) Z :=
  ⟨fun n => Fin.elim0 n,fun n => Fin.elim0 n,fun n => Fin.elim0 n⟩

theorem empty_all (z : Z) : z ∈ (empty Z).remains := by
  intro h
  obtain ⟨i,_⟩ := mem_iUnion.mp h
  exact Fin.elim0 i

def emptyExtension (Z : Type u) [TopologicalSpace Z] : Extension (empty Z) :=
  ⟨fun n => Fin.elim0 n,fun n => Fin.elim0 n,fun n => Fin.elim0 n,fun n => Fin.elim0 n⟩

def initial (Z : Type u) [TopologicalSpace Z] {P : Fin 0 → Type u} [∀ i,TopologicalSpace (P i)]
    (B : ∀ i,Disks 4 Unit (P i)) (φ : Fin 0 → Rim ≃ₜ Rim) : ClosedSum Z (empty Z) B φ where
  base := Subtype.val
  limb n := Fin.elim0 n
  left := (emptyExtension Z).closed.isClosedEmbedding_subtypeVal
  right n := Fin.elim0 n
  disj n := Fin.elim0 n
  seam n := Fin.elim0 n
  covers x := .inl ⟨⟨x,empty_all x⟩,rfl⟩

variable [CompactSpace Z] [T2Space Z] [Finite ι] [∀ i,T2Space (S i)]
    [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    (r : ι) (v : S r)

include v in
theorem Sequence.star (seq : Sequence a k P B φ W g) :
    ∃ (A : Disks 4 (Fin k) Z) (F : ClosedSum W A B φ),
      Nonempty (Extension A) ∧ Protects a F g := by
  induction seq with
  | refl =>
    exact ⟨empty Z,initial Z _ _,⟨emptyExtension Z⟩,
      fun i y => ⟨fun n => Fin.elim0 n,empty_all _,rfl⟩⟩
  | @attach k P tp B φ W Y tw ty H th J cw mw hw sw conn o s es prev b pos ds D disk G g next ih =>
    obtain ⟨A,F,⟨E⟩,kept⟩ := ih
    have ne : ((SmoothInterior.inclusion J W) ⁻¹' Old.core (B:=B) (φ:=φ) F).Nonempty := by
      obtain ⟨no,h,eq⟩ := kept r v
      refine ⟨s r v,?_⟩
      change (s r v).val ∈ Old.core (B:=B) (φ:=φ) F
      change F.base ⟨a r v,h⟩ = (s r v).val at eq
      rw [← eq]
      exact (Old.in_core (B:=B) (φ:=φ) F ⟨a r v,h⟩).mpr no
    obtain ⟨C,m,al,ext,fix⟩ := align J o s es b pos ds (B:=B) (φ:=φ) F E ne disk
    refine ⟨C.more,al.join G,ext,?_⟩
    intro i y
    obtain ⟨no,h,eq⟩ := kept i y
    obtain ⟨h',nx⟩ := next i y
    let z : A.remains := ⟨a i y,h⟩
    have old : F.base z = (s i y).val := eq
    have fx : m (F.base z) = F.base z := by rw [old,fix]
    obtain ⟨hz,ez⟩ := al.fixed_point G z fx (old.symm ▸ h')
    refine ⟨?_,hz,ez.trans ((congrArg G.base (Subtype.ext old)).trans nx)⟩
    intro n x
    cases n using Fin.cases with
    | succ j => exact no j x
    | zero =>
      intro bad
      have same : C.asOld x = z := Subtype.ext bad
      have pt := al x
      rw [same,fx,old,disk] at pt
      exact disjoint_left.mp ds (mem_range_self x)
        (mem_iUnion.mpr ⟨i,y,Subtype.ext pt⟩)

end SurfaceConcordance.Sum.Glue.Six
