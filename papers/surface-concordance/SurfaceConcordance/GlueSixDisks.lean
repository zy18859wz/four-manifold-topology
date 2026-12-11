import SurfaceConcordance.GlueQuotient
import SurfaceConcordance.GlueMotion

/-! Adding one disk on the original side of a star. Its coordinates need
only be topological open coordinates. The previous smooth structure need
not be transported across any of the attaching spheres. -/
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

structure New (A : Disks 4 (Fin k) Z) where
  disk : C(Disk,Z)
  inj : Function.Injective disk
  apart : ∀ i x y, disk x ≠ A.e i y

namespace New
variable (C : New A)

def more : Disks 4 (Fin (k+1)) Z where
  e := Fin.cons C.disk A.e
  inj i := by
    cases i using Fin.cases with
    | zero => exact C.inj
    | succ i => exact A.inj i
  disj := by
    intro i j h x y
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact C.apart _ _ _
    · exact (C.apart _ _ _).symm
    · exact A.disj _ _ (fun e => h (congrArg Fin.succ e)) x y

theorem mem {z : Z} : z ∈ C.more.remains ↔ z ∈ A.remains ∧
    ∀ x : Disk,‖x.val‖ < 1 → C.disk x ≠ z := by
  constructor
  · intro h
    constructor
    · intro e
      obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp e
      exact h (mem_iUnion.mpr ⟨i.succ,x,hx,ex⟩)
    · exact fun x hx ex => h (mem_iUnion.mpr ⟨0,x,hx,ex⟩)
  · rintro ⟨old,new⟩ e
    obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp e
    cases i using Fin.cases with
    | zero => exact new x hx ex
    | succ i => exact old (mem_iUnion.mpr ⟨i,x,hx,ex⟩)

def retain (x : C.more.remains) : A.remains := ⟨x.val,(C.mem.mp x.property).1⟩
theorem retain_cont : Continuous C.retain := continuous_subtype_val.subtype_mk _
theorem retain_inj : Function.Injective C.retain :=
  fun _ _ h => by have e := congrArg Subtype.val h; exact Subtype.ext e

def asOld (x : Disk) : A.remains := ⟨C.disk x,by
  intro h
  obtain ⟨i,y,_,e⟩ := mem_iUnion.mp h
  exact C.apart i x y e.symm⟩

theorem asOld_cont : Continuous C.asOld := C.disk.continuous.subtype_mk _

theorem retain_zero (ψ : Fin (k+1) → Rim ≃ₜ Rim) (z : Rim) :
    C.retain (C.more.face ψ 0 z) = C.asOld (rim (ψ 0 z)) := rfl

theorem retain_succ (ψ : Fin (k+1) → Rim ≃ₜ Rim) (i : Fin k) (z : Rim) :
    C.retain (C.more.face ψ i.succ z) = A.face (fun n => ψ n.succ) i z := rfl
end New

abbrev Old (W : Type u) [TopologicalSpace W] (A : Disks 4 (Fin k) Z)
    (B : ∀ i, Disks 4 Unit (P i)) (φ : Fin (k+1) → Rim ≃ₜ Rim) :=
  ClosedSum W A (P:=fun n => P n.succ) (fun n => B n.succ) (fun n => φ n.succ)

abbrev Step (Y : Type u) [TopologicalSpace Y] (D : Disks 4 Unit W)
    {Q : Type u} [TopologicalSpace Q] (T : Disks 4 Unit Q) (ψ : Rim ≃ₜ Rim) :=
  Joined (D.face (fun _ => ψ)) (B:=fun _ => T.remains) (fun _ => T.face plain ()) Y

/-- An equation on the *parametrized* new disk. It is proved by the
geometric construction before it is used in the reassociation. -/
def Aligned (F : Old W A B φ) (m : W ≃ₜ W) (D : Disks 4 Unit W) (C : New A) :=
  ∀ x, m (F.base (C.asOld x)) = D.e () x

namespace Aligned
variable {F : Old W A B φ} {m : W ≃ₜ W} {C : New A} (a : Aligned F m D C)

include a in
theorem base_iff (z : A.remains) : m (F.base z) ∈ D.remains ↔ z.val ∈ C.more.remains := by
  rw [C.mem,and_iff_right z.property]
  constructor
  · intro h x hx eq
    have e : C.asOld x = z := Subtype.ext eq
    exact h (mem_iUnion.mpr ⟨(),x,hx,(a x).symm.trans (congrArg (m ∘ F.base) e)⟩)
  · intro h e
    obtain ⟨⟨⟩,x,hx,ex⟩ := mem_iUnion.mp e
    exact h x hx (congrArg Subtype.val
      (F.left.isEmbedding.injective (m.injective ((a x).trans ex))))

include a in
theorem away (i : Fin k) (x : (B i.succ).remains) (y : Disk) :
    m (F.limb i x) ≠ D.e () y := by
  intro h
  obtain ⟨z,eq,_⟩ := (F.seam i _ _).mp (m.injective ((a y).trans h.symm))
  exact C.apart i y _ (congrArg Subtype.val eq.symm)

def toBase (z : C.more.remains) : D.remains :=
  ⟨m (F.base (C.retain z)),(a.base_iff _).mpr z.property⟩

def toLimb (i : Fin k) (x : (B i.succ).remains) : D.remains :=
  ⟨m (F.limb i x),by
    intro h
    obtain ⟨⟨⟩,y,_,e⟩ := mem_iUnion.mp h
    exact a.away i x y e.symm⟩

theorem face (x : Rim) :
    a.toBase (C.more.face φ 0 x) = D.face (fun _ => φ 0) () x := Subtype.ext (a _)

theorem left : IsClosedEmbedding a.toBase := by
  have emb : IsEmbedding C.retain :=
    (IsEmbedding.of_comp_iff (g:=Subtype.val) IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
  have k : IsClosedEmbedding (m ∘ F.base) := m.isClosedEmbedding.comp F.left
  apply restrictClosed (k.isEmbedding.comp emb) _ k.isClosed_range
  intro p hp
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z.val,(a.base_iff z).mp hp⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨C.retain x,rfl⟩

theorem right (i : Fin k) : IsClosedEmbedding (a.toLimb i) := by
  have k : IsClosedEmbedding (m ∘ F.limb i) := m.isClosedEmbedding.comp (F.right i)
  exact restrictClosed (U:=D.remains) k.isEmbedding (fun y => (a.toLimb i y).property) k.isClosed_range (fun _ _ => Iff.rfl)

end Aligned
end SurfaceConcordance.Sum.Glue.Six
