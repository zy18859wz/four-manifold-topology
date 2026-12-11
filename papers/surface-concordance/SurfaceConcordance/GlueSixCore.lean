import SurfaceConcordance.GlueSixRadial
import SurfaceConcordance.GlueSixJoin

/-! The genuine open part of the original piece and its inverse coordinates.
All previous extensions can be shrunk off the new disk simultaneously. -/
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

theorem New.extend [CompactSpace Z] [T2Space Z] (C : New A) (E : Extension A)
    (d : Euc 4 → Z) (ed : IsOpenEmbedding d) (hd : ∀ x : Disk,d x.val = C.disk x) :
    Nonempty (Extension C.more) := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cl : IsClosed (⋃ i,range (A.e i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (A.e i).continuous).isClosed
  have dis : Disjoint (range C.disk) (⋃ i,range (A.e i)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ h
    obtain ⟨i,y,eq⟩ := mem_iUnion.mp h
    exact C.apart i x y eq.symm
  obtain ⟨U,V,ou,ov,hu,hv,uv⟩ :=
    normal_separation (isCompact_range C.disk.continuous).isClosed cl dis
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

namespace Old
variable (F : Old W A B φ)

def core : Set W := (⋃ i,range (F.limb i))ᶜ

theorem core_open : IsOpen F.core :=
  (isClosed_iUnion_of_finite fun i => (F.right i).isClosed_range).isOpen_compl

theorem in_core (x : A.remains) :
    F.base x ∈ F.core ↔ ∀ i y, A.e i y ≠ x.val := by
  constructor
  · intro h i y eq
    have hy : ‖y.val‖ = 1 := (A.holds i y).mp (eq.symm ▸ x.property)
    let t : Rim := ⟨y.val,mem_sphere_zero_iff_norm.mpr hy⟩
    let z := (φ i.succ).symm t
    have hx : A.face (fun n => φ n.succ) i z = x := by
      apply Subtype.ext
      change A.e i (rim (φ i.succ ((φ i.succ).symm t))) = _
      rw [Homeomorph.apply_symm_apply]
      exact eq
    exact h (mem_iUnion.mpr ⟨i,_,((F.meet i z).symm.trans (congrArg F.base hx))⟩)
  · intro h e
    obtain ⟨i,y,eq⟩ := mem_iUnion.mp e
    obtain ⟨t,ex,_⟩ := (F.seam i _ _).mp eq.symm
    exact h i _ (congrArg Subtype.val ex)

theorem original (x : F.core) : ∃ z, F.base z = x.val := by
  rcases F.covers x.val with h|⟨i,y,e⟩
  · exact h
  exact (x.property (mem_iUnion.mpr ⟨i,y,e⟩)).elim

def oldPoint (x : F.core) := (F.original x).choose
def back (x : F.core) : Z := (F.oldPoint x).val

theorem recover (x : F.core) : F.base (F.oldPoint x) = x.val := (F.original x).choose_spec

theorem avoid (x : F.core) (i : Fin k) (y : Disk) : F.back x ≠ A.e i y :=
  ((F.in_core (F.oldPoint x)).mp (by rw [F.recover]; exact x.property) i y).symm

theorem image : range F.back = (⋃ i,range (A.e i))ᶜ := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩ h
    obtain ⟨i,y,eq⟩ := mem_iUnion.mp h
    exact F.avoid x i y eq.symm
  intro h
  have no (i : Fin k) (y : Disk) : A.e i y ≠ z := fun e => h (mem_iUnion.mpr ⟨i,y,e⟩)
  have hz : z ∈ A.remains := by
    intro e
    obtain ⟨i,y,_,eq⟩ := mem_iUnion.mp e
    exact no i y eq
  let x : A.remains := ⟨z,hz⟩
  let p : F.core := ⟨F.base x,(F.in_core x).mpr no⟩
  exact ⟨p,congrArg Subtype.val (F.left.isEmbedding.injective (F.recover p) :
    F.oldPoint p = x)⟩

theorem back_open [T2Space Z] : IsOpenEmbedding F.back := by
  have emb : IsEmbedding F.oldPoint := by
    apply F.left.isEmbedding.of_comp_iff.mp
    rw [show F.base ∘ F.oldPoint = Subtype.val from funext F.recover]
    exact IsEmbedding.subtypeVal
  refine ⟨IsEmbedding.subtypeVal.comp emb,?_⟩
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  rw [F.image]
  exact (isClosed_iUnion_of_finite fun i => (isCompact_range (A.e i).continuous).isClosed).isOpen_compl

end Old
end SurfaceConcordance.Sum.Glue.Six
