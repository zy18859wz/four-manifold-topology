module

public import Brunnian.Algebra.Signed
public import Brunnian.Geometry.SurgeryGroup
public import Brunnian.CoverGroups.Power
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Definition 4.2

We use the degree-one Hurewicz model for H₁, written multiplicatively.
The first entry of a pair is literally the two-element orbit under inversion.
A witness includes a *free basis* containing y. Primitivity of its H₁ class
is deduced separately. All covers and all framed circle surgeries are
quantified over, without specifying meridian markings.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set
open Multiplicative (ofAdd)

abbrev HOne (M : Four) := Group.Abelianization M.π
abbrev CyclicGroup (d : ℕ) := Multiplicative (ZMod d)

section Primitive
variable {G H : Type} [Group G] [Group H]

/-- Membership in a finite free basis. -/
def BasisElement (y : G) : Prop :=
  ∃ (n : ℕ) (b : FreeGroup (Fin n) ≃* G) (i : Fin n), b (FreeGroup.of i) = y

/-- A rank-one direct summand, with sign immaterial. -/
def PrimitiveVector (v : Group.Abelianization G) : Prop :=
  ∃ l : Group.Abelianization G →* Zed, Signed (l v) zGen

theorem BasisElement.map {y : G} (h : BasisElement y) (e : G ≃* H) : BasisElement (e y) := by
  obtain ⟨n,b,i,rfl⟩ := h
  exact ⟨n,b.trans e,i,rfl⟩

theorem BasisElement.coordinates {m : ℕ} (b : FreeGroup (Fin m) ≃* G)
    {y : G} (h : BasisElement y) :
    ∃ a : MulAut (FreeGroup (Fin m)), ∃ i, a (FreeGroup.of i) = b.symm y := by
  obtain ⟨n,c,i,rfl⟩ := h
  have e := Equiv.ofFreeGroupEquiv (c.trans b.symm)
  have hn : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst n
  exact ⟨c.trans b.symm,i,rfl⟩

theorem BasisElement.homology {y : G} (h : BasisElement y)
    {v : Group.Abelianization G} (hv : Signed v (Group.Abelianization.of y)) :
    PrimitiveVector v := by
  obtain ⟨n,b,i,rfl⟩ := h
  let l := (FreeGroup.lift (fun j : Fin n => if j = i then zGen else (1 : Zed))).comp
    b.symm.toMonoidHom
  let t : Group.Abelianization G →* Zed := Group.Abelianization.lift l
  refine ⟨t, ?_⟩
  have ht : t (Group.Abelianization.of (b (FreeGroup.of i))) = zGen := by
    change l (b (FreeGroup.of i)) = _
    simp [l]
  exact (hv.map t).trans (Or.inl ht)

end Primitive

/-- A successful framed circle surgery on a specified free homotopy class. -/
def CanOperate (M : Four) (x : M.π) : Prop :=
  ∃ (Y : Four) (u v p : V → V), Represents M u x ∧ Surgery M.pts Y.pts u v p ∧ FitsJ Y

/-- Membership in the cyclic surgery invariant, pulled back along the
projection of H₁ onto its quotient by sign. -/
def Detects (M : Four) (v : HOne M) (d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ (y : M.π) (χ : M.π →* CyclicGroup d),
    BasisElement y ∧ Signed v (Group.Abelianization.of y) ∧ χ y = ofAdd 1 ∧
    ∃ (T : Four) (p : Cover T M), p.π.range = χ.ker ∧
      ∃ x : T.π, p.π x = y ^ d ∧ CanOperate T x

def signedClass {G : Type} [Group G] (v : G) : Set G := {v,v⁻¹}

def cyclicSurgery (M : Four) : Set (Set (HOne M) × ℕ) :=
  {z | ∃ v, z.1 = signedClass v ∧ Detects M v z.2}

variable {M N : Four} {v w : HOne M} {d : ℕ}

theorem Detects.primitive (h : Detects M v d) : PrimitiveVector v := by
  obtain ⟨_,_,_,hy,hv,_⟩ := h
  exact hy.homology hv

theorem Detects.congr (h : Detects M v d) (e : Signed w v) : Detects M w d := by
  obtain ⟨hd,y,χ,hy,hv,hχ,rest⟩ := h
  exact ⟨hd,y,χ,hy,e.trans hv,hχ,rest⟩

@[simp] theorem mem_cyclicSurgery :
    (signedClass v,d) ∈ cyclicSurgery M ↔ Detects M v d := by
  constructor
  · rintro ⟨w,h,hw⟩
    have he : signedClass v = signedClass w := h
    have hx : v ∈ signedClass w := he ▸ (show v ∈ signedClass v by simp [signedClass])
    exact hw.congr (by simpa [signedClass,Signed] using hx)
  · exact fun h => ⟨v,rfl,h⟩

/-- Actual first homology map of an embedding, in the Hurewicz model. -/
def Emb.hOne (i : Emb M N) : HOne M →* HOne N := Group.Abelianization.map i.π

@[simp] theorem Emb.hOne_apply (i : Emb M N) (x : M.π) :
    i.hOne (Group.Abelianization.of x) = Group.Abelianization.of (i.π x) := rfl

theorem Emb.hOne_ext (i j : Emb M N) (h : EqOn i.f j.f M.pts) : i.hOne = j.hOne := by
  obtain ⟨u,hu⟩ := (i.induced.congr h).conjugate j.induced
  apply Group.Abelianization.hom_ext
  apply MonoidHom.ext
  intro x
  change Group.Abelianization.of (i.π x) = Group.Abelianization.of (j.π x)
  rw [hu,map_mul,map_mul,map_inv,mul_comm (Group.Abelianization.of u),mul_inv_cancel_right]

theorem Emb.hOne_equiv (i : Emb M N) (hi : Bijective i.π) :
    (i.equiv hi).abelianizationCongr.toMonoidHom = i.hOne := rfl

end Brunnian
