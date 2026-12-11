import SurfaceConcordance.EightUniformAgreement
import SurfaceConcordance.SevenTransport

/-! Keep the smooth coordinate change in Lemma 7.2 and choose the
auxiliary disk in any prescribed open subset of the current core. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


variable {k : ℕ} {W Z Y : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y]
    {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
    {A : Disks 4 (Fin k) Z} {D : Disks 4 Unit W}
open SmoothInterior
variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W]
    [ConnectedSpace W] (o : InteriorOrientation J W)
    (s : ∀ i,C(S i,space J W)) (es : ∀ i,InteriorEmbedding J (s i))
    (b : C(Disk,space J W)) (pos : PositiveInterior J o b)
    (ds : Disjoint (range b) (⋃ i,range (s i)))

include es pos ds in
theorem move_with_homotopy (U : Set W) (op : IsOpen U)
    (ne : ((SmoothInterior.inclusion J W) ⁻¹' U).Nonempty) :
    ∃ (e : C(Disk,W)) (d : Euc 4 → W) (m : Diffeomorph J J W W ∞),
      IsOpenEmbedding d ∧ range d ⊆ U ∧ (∀ x : Disk,d x.val = e x) ∧
      (∀ x, m (e x) = (b x).val) ∧
      (ContinuousMap.id W).Homotopic (⟨m.symm,m.symm.continuous⟩ : C(W,W)) ∧
      ∀ i y,m (s i y).val = (s i y).val := by
  let j := SmoothInterior.inclusion J W
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  have thin (i) (V : Set (space J W)) (ov : IsOpen V) (nv : V.Nonempty) :
      (V \ range (s i)).Nonempty := by
    have h : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (s i) := es i
    exact lower_dimensional_image (𝓡 2) (n:=4) (by simp [Euc])
      (s i) (h.contMDiff.mdifferentiable (by simp)) V ov nv
  obtain ⟨oo,x,hx⟩ := avoid_finite _ (fun i => (isCompact_range (s i).continuous).isClosed)
    thin _ (op.preimage j.continuous) ne
  obtain ⟨b',p',_,sub⟩ := positive_ball o oo hx
  obtain ⟨Φ,mov⟩ := lemma_7_2 J s es o b b' pos p' ds
    (disjoint_left.mpr fun _ h => (sub h).2)
  let D' : Disks 4 Unit (space J W) :=
    ⟨fun _ => b',fun _ => p'.1,fun i k h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨E⟩ := External.disk_extension (by decide) (𝓡 4) D' (fun _ => p'.2.1)
  obtain ⟨d,ed,ag,inside,_⟩ := shrink (j ∘ E.chart ())
    ((openEmbedding J W).comp (E.emb ())) U op (by
      intro x
      rw [Function.comp_apply,E.agrees]
      exact (sub (mem_range_self x)).1)
  refine ⟨j.comp b',d,(Φ 1).symm,ed,inside,?_,?_,
    ⟨⟨⟨fun z => Φ z.1 z.2,mov.1.continuous⟩,mov.2.1,fun _ => rfl⟩⟩,?_⟩
  · intro x
    exact (ag x).trans (congrArg j (E.agrees () x))
  · intro x
    exact (Φ 1).injective (((Φ 1).apply_symm_apply _).trans (mov.2.2.1 x).symm)
  · intro i y
    obtain ⟨V,_,_,inc,fix⟩ := mov.2.2.2
    have eq := fix 1 (s i y).val (inc (.inl ⟨s i y,mem_iUnion.mpr ⟨i,y,rfl⟩,rfl⟩))
    exact (Φ 1).injective (((Φ 1).apply_symm_apply _).trans eq.symm)

variable [T2Space Z] [CompactSpace Z]

include es pos ds in
theorem align_with_homotopy (F : Old W A B φ) (E : Extension A)
    (U : Set W) (op : IsOpen U) (subCore : U ⊆ F.core)
    (ne : ((SmoothInterior.inclusion J W) ⁻¹' U).Nonempty)
    (disk : ∀ x,D.e () x = (b x).val) :
    ∃ (C : New A) (m : Diffeomorph J J W W ∞),
      Aligned F m.toHomeomorph D C ∧ Nonempty (Extension C.more) ∧
      (∀ x, F.base (C.asOld x) ∈ U) ∧
      (ContinuousMap.id W).Homotopic (⟨m.symm,m.symm.continuous⟩ : C(W,W)) ∧
      ∀ i y,m (s i y).val = (s i y).val := by
  obtain ⟨e,d,m,ed,small,ag,me,hom,fix⟩ := move_with_homotopy J o s es b pos ds U op ne
  have sub := small.trans subCore
  let d' := Set.codRestrict d F.core (fun x => sub (mem_range_self x))
  have emb : IsOpenEmbedding d' := by
    refine ⟨ed.isEmbedding.codRestrict _ _,?_⟩
    have r : range d' = Subtype.val ⁻¹' range d := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact mem_range_self _,by
        rintro ⟨u,hu⟩
        exact ⟨u,Subtype.ext hu⟩⟩
    rw [r]
    exact ed.isOpen_range.preimage continuous_subtype_val
  let c := F.back ∘ d'
  have ec := F.back_open.comp emb
  let C : New A :=
    { disk := ⟨fun x => c x.val,ec.continuous.comp continuous_subtype_val⟩
      inj := ec.injective.comp Subtype.val_injective
      apart := fun i x y => F.avoid (d' x.val) i y }
  refine ⟨C,m,?_,C.extend E c ec (fun _ => rfl),?_,hom,fix⟩
  swap
  · intro x
    change F.base (F.oldPoint (d' x.val)) ∈ U
    rw [F.recover]
    exact small (mem_range_self _)
  intro x
  have h : C.asOld x = F.oldPoint (d' x.val) := rfl
  rw [h,F.recover]
  exact (congrArg m (ag x)).trans ((me x).trans (disk x).symm)

end SurfaceConcordance.Sum.Glue.Six.History

