import SurfaceConcordance.SevenFurther

/-! In Section 8 the original side is the open interior. Only the finitely
many disk images need be compact in the ball alignment argument. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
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

theorem New.extend_open [T2Space Z] (C : New A) (E : Extension A)
    (d : Euc 4 → Z) (ed : IsOpenEmbedding d) (hd : ∀ x : Disk,d x.val = C.disk x) :
    Nonempty (Extension C.more) := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cl : IsCompact (⋃ i,range (A.e i)) :=
    isCompact_iUnion fun i => isCompact_range (A.e i).continuous
  have dis : Disjoint (range C.disk) (⋃ i,range (A.e i)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ h
    obtain ⟨i,y,eq⟩ := mem_iUnion.mp h
    exact C.apart i x y eq.symm
  obtain ⟨U,V,ou,ov,hu,hv,uv⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_range C.disk.continuous) cl dis
  obtain ⟨c,ec,hc,cu,_⟩ := shrink d ed U ou
    (fun x => hu ⟨x,(hd x).symm⟩)
  choose b eb hb bv be using fun i =>
    shrink (E.chart i) (E.emb i) V ov
      (fun x => hv (mem_iUnion.mpr ⟨i,x,(E.agrees i x).symm⟩))
  refine ⟨⟨Fin.cons c b,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ec
    | succ i => exact eb i
  · intro i j ne x y
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j =>
        change c x ≠ b j y
        intro eq
        exact disjoint_left.mp uv (cu (mem_range_self x)) (bv j ⟨y,eq.symm⟩)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change b i x ≠ c y
        intro eq
        exact disjoint_left.mp uv (cu (mem_range_self y)) (bv i ⟨x,eq⟩)
      | succ j =>
        change b i x ≠ b j y
        obtain ⟨u,hu⟩ := be i (mem_range_self x)
        obtain ⟨v,hv⟩ := be j (mem_range_self y)
        rw [← hu,← hv]
        exact E.disj _ _ (fun eq => ne (congrArg Fin.succ eq)) _ _
  · intro i x
    cases i using Fin.cases with
    | zero => exact (hc x).trans (hd x)
    | succ i => exact (hb i x).trans (E.agrees i x)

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

variable [T2Space Z] 

include es pos ds in
theorem align_open (F : Old W A B φ) (E : Extension A)
    (U : Set W) (op : IsOpen U) (subCore : U ⊆ F.core)
    (ne : ((SmoothInterior.inclusion J W) ⁻¹' U).Nonempty)
    (disk : ∀ x,D.e () x = (b x).val) :
    ∃ (C : New A) (m : Diffeomorph J J W W ∞),
      Aligned F m.toHomeomorph D C ∧ Nonempty (Extension C.more) ∧
      (∀ x, F.base (C.asOld x) ∈ U) ∧
      ∀ i y,m (s i y).val = (s i y).val := by
  obtain ⟨e,d,m,ed,small,ag,me,fix⟩ := move_smooth_into J o s es b pos ds U op ne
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
  refine ⟨C,m,?_,C.extend_open E c ec (fun _ => rfl),?_,fix⟩
  swap
  · intro x
    change F.base (F.oldPoint (d' x.val)) ∈ U
    rw [F.recover]
    exact small (mem_range_self _)
  intro x
  have h : C.asOld x = F.oldPoint (d' x.val) := rfl
  rw [h,F.recover]
  exact (congrArg m (ag x)).trans ((me x).trans (disk x).symm)

end SurfaceConcordance.Sum.Glue.Six
