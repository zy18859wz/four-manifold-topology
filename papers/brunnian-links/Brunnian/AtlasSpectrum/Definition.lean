module

public import Brunnian.Atlas.CoverLoops
public import Brunnian.Atlas.CoverCharts
public import Brunnian.Atlas.Essential
public import Brunnian.Cyclic.Definition

/-!
# Cyclic surgery in smooth atlases

All the manifolds involved in a witness have their own topologies and
smooth atlases. The solid handle and the filling cap use the fixed product
coordinates, so equality along the seam retains the framing. The free
circle carries an arbitrary path from its basepoint to the chosen point.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function CategoryTheory

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- A solid product chart in the interior. Only values on R are used. -/
def Tube (A : Atlas 4 E) (R : Region) (u : V → E) : Prop :=
  ∃ M : Four, M.pts = R ∧
    (native M).Embedding A (fun z : M.pts => u z.val) univ A.interior

/-- A single framed circle surgery. The exterior identification sends
the two copies of the product boundary to each other pointwise. -/
structure Surgery (A : Atlas 4 E) (B : Atlas 4 F) (u : V → E) (v : V → F)
    (r : E → F) : Prop where
  old : A.Tube handle u
  new : B.Tube cap v
  outside : A.Diffeomorphism B r (u '' int4 handle)ᶜ (v '' int4 cap)ᶜ
  seamEq : ∀ z ∈ seam, r (u z) = v z

/-- A parametrized oriented core and a choice of path to x. -/
def Represents (A : Atlas 4 E) (x : E) (u : V → E) (g : FundamentalGroup E x) : Prop :=
  ∃ (C : Body 1) (f : C(C.pts,E)) (e : Zed ≃* C.π)
    (a : FundamentalGroupoid.mk (f C.base) ≅ FundamentalGroupoid.mk x),
    C.pts = sphere 1 ∧ (∀ z : C.pts, f z = u z.val) ∧
    (native C).Embedding A f univ univ ∧
    a.conj (FundamentalGroup.map f C.base (e zGen)) = g

/-- The surgered manifold has a smooth embedding in a standard connected
sum whose induced map on fundamental groups is injective. -/
def CanOperate (A : Atlas 4 E) (x : E) (g : FundamentalGroup E x) : Prop :=
  ∃ (F : Type) (_ : TopologicalSpace F) (_ : ConnectedSpace F)
    (B : Atlas 4 F) (u : V → E) (v : V → F) (r : E → F),
    A.Represents x u g ∧ A.Surgery B u v r ∧ B.FaithfulEmbedding

/-- Test a particular element of the fundamental group. The character
and the subgroup are based at x. The point z above x is part of the data. -/
def Test (A : Atlas 4 E) (x : E) (y : FundamentalGroup E x) (d : ℕ) : Prop :=
  2 ≤ d ∧ BasisElement y ∧
  ∃ χ : FundamentalGroup E x →* CyclicGroup d, χ y = Multiplicative.ofAdd 1 ∧
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : ConnectedSpace T) (D : Atlas 4 T)
    (p : D.Covering A) (z : T) (hz : p.f z = x),
    (p.πAt hz).range = χ.ker ∧
    ∃ g : FundamentalGroup T z, p.πAt hz g = y ^ d ∧ D.CanOperate z g

abbrev HOne (E : Type) [TopologicalSpace E] (x : E) :=
  Group.Abelianization (FundamentalGroup E x)

def Detects (A : Atlas 4 E) (x : E) (v : HOne E x) (d : ℕ) : Prop :=
  ∃ y, Signed v (Group.Abelianization.of y) ∧ A.Test x y d

/-- The signed invariant in the abelianized fundamental group at x. -/
def cyclicSurgery (A : Atlas 4 E) (x : E) : Set (Set (HOne E x) × ℕ) :=
  {z | ∃ v, z.1 = signedClass v ∧ A.Detects x v z.2}

variable {A : Atlas 4 E} {x : E} {v w : HOne E x} {d : ℕ}

theorem Detects.congr (h : A.Detects x v d) (he : Signed w v) : A.Detects x w d := by
  obtain ⟨y,hv,hy⟩ := h
  exact ⟨y,he.trans hv,hy⟩

theorem Detects.primitive (h : A.Detects x v d) : PrimitiveVector v := by
  obtain ⟨y,hv,_,hy,_⟩ := h
  exact hy.homology hv

@[simp] theorem mem_cyclicSurgery :
    (signedClass v,d) ∈ A.cyclicSurgery x ↔ A.Detects x v d := by
  constructor
  · rintro ⟨w,h,hw⟩
    change signedClass v = signedClass w at h
    have k : v ∈ signedClass w := h ▸ (show v ∈ signedClass v by simp [signedClass])
    exact hw.congr (by simpa [signedClass,Signed] using k)
  · exact fun h => ⟨v,rfl,h⟩

end Brunnian.Classifying.Atlas
