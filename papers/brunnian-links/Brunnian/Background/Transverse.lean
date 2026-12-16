module

public import Brunnian.Background.Immersion
public import Brunnian.Geometry.Ambient
public import Brunnian.Geometry.Homotopy
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# General position for a family of curves

The input is the relative transversality theorem, stated by the two rank
tests in local coordinates. It allows target dimensions below four. In
particular the input does not assert injectivity or regularity of any
intermediate map. We prove these in dimension at least four using the
dimensions of the domains of the two differentials.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set
open scoped ContDiff

/-- Free homotopy with values in the specified ambient space. -/
def FreelyHomotopic (A X : Region) (f g : V → V) : Prop :=
  ∃ p q : C(A,X), (∀ x, (p x).val = f x.val) ∧ (∀ x, (q x).val = g x.val) ∧ p.Homotopic q

namespace Curve
variable {ι : Type}

/-- An indexed family of embeddings, with disjoint images. -/
structure System (A Y : Region) (f : ι → V → V) : Prop where
  emb : ∀ i, IsEmb (f i) A Y
  disjoint : Pairwise (fun i j => Disjoint (f i '' A) (f j '' A))

variable {A Y : Region} {f g : ι → V → V}

theorem System.congr (h : System A Y f) (e : ∀ i, EqOn (g i) (f i) A) : System A Y g := by
  refine ⟨fun i => (h.emb i).congr (e i),?_⟩
  intro i j hij
  rw [image_congr (e i),image_congr (e j)]
  exact h.disjoint hij

def atTime (F : ι → ℝ × V → V) (t : ℝ) (i : ι) (x : V) := F i (t,x)

def velocity (F : ℝ × V → V) (c : ℝ → V) (z : ℝ × ℝ) : V :=
  fun j => deriv (fun s => F (z.1,c s) j) z.2

def difference (F G : ℝ × V → V) (c d : ℝ → V) (z : ℝ × ℝ × ℝ) : V :=
  F (z.1,c z.2.1) - G (z.1,d z.2.2)

/-- Rank at least the codimension of the bad stratum. At a zero of velocity
or a coincidence of images the derivative in ambient coordinates takes
values in the tangent of the target, which has dimension k. -/
def FullRank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (h : E → V) (p : E) : Prop :=
  k ≤ Module.finrank ℝ (fderiv ℝ h p).toLinearMap.range

theorem FullRank.le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E] {k : ℕ} {h : E → V} {p : E} (a : FullRank k h p) :
    k ≤ Module.finrank ℝ E :=
  Nat.le_trans a (LinearMap.finrank_range_le _)

/-- Relative one-jet and two-point transversality for positive interior times.
The second condition tests both distinct components and distinct points of
the same component. -/
structure Transverse (k : ℕ) (A Y : Region) (F : ι → ℝ × V → V) : Prop where
  smooth : ∀ i, SmoothOn (F i) (TrackSpace A)
  maps : ∀ i, MapsTo (F i) (TrackSpace A) Y
  jets : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ x ∈ A, ∃ c, ArcAt A x c ∧
    (velocity (F i) c (t,0) = 0 → FullRank k (velocity (F i) c) (t,0))
  pairs : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i j, ∀ x ∈ A, ∀ y ∈ A, (i,x) ≠ (j,y) →
    F i (t,x) = F j (t,y) → ∃ c d, ArcAt A x c ∧ ArcAt A y d ∧
      FullRank k (difference (F i) (F j) c d) (t,0,0)

/-- The relative smooth approximation and transversality input. A homotopy
can be perturbed to be transverse, staying in its homotopy class. When the
two end systems already consist of disjoint embeddings, keep them fixed.
For maps meeting the boundary one first pushes into the interior by a collar. -/
def RelativeTransversality : Prop :=
  ∀ {k : ℕ} (A : Body 1) (X : Body k), A.Closed →
    ∀ {ι : Type} [Finite ι] {f g : ι → V → V},
    (∀ i, FreelyHomotopic A.pts X.pts (f i) (g i)) →
    ∃ F : ι → ℝ × V → V, Transverse k A.pts (inside k X.pts) F ∧
      (∀ i, FreelyHomotopic A.pts X.pts (f i) (atTime F (1/2) i)) ∧
      (System A.pts (inside k X.pts) f → System A.pts (inside k X.pts) g →
        (∀ i, EqOn (atTime F 0 i) (f i) A.pts) ∧ (∀ i, EqOn (atTime F 1 i) (g i) A.pts))

variable {k : ℕ} {F : ι → ℝ × V → V} {t : ℝ}

theorem Transverse.regular (h : Transverse k A Y F) (hk : 4 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i : ι) (x : V) (hx : x ∈ A) : RegularAt A (atTime F t i) x := by
  obtain ⟨c,hc,a⟩ := h.jets t ht i x hx
  by_contra hn
  have z : velocity (F i) c (t,0) = 0 := by
    funext j
    by_contra h'
    exact hn ⟨c,j,hc,h'⟩
  have b := (a z).le
  simp only [Module.finrank_prod,Module.finrank_self] at b
  omega

theorem Transverse.injective (h : Transverse k A Y F) (hk : 4 ≤ k) (ht : t ∈ Ioo (0 : ℝ) 1)
    {i j : ι} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (he : atTime F t i x = atTime F t j y) : (i,x) = (j,y) := by
  by_contra hn
  obtain ⟨_,_,_,_,a⟩ := h.pairs t ht i j x hx y hy hn he
  have b := a.le
  simp only [Module.finrank_prod,Module.finrank_self] at b
  omega

theorem Transverse.embeddings (h : Transverse k A Y F) (hk : 4 ≤ k) (hc : IsCompact A)
    (ht : t ∈ Ioo (0 : ℝ) 1) : System A Y (atTime F t) := by
  have m : MapsTo (fun x => (t,x)) A (TrackSpace A) :=
    fun _ hx => ⟨Ioo_subset_Icc_self ht,hx⟩
  refine ⟨fun i => embedded hc ((h.maps i).comp m)
    ((h.smooth i).comp (.of_contDiff (contDiff_const.prodMk contDiff_id)) m)
    (fun _ hx _ hy he => congrArg Prod.snd (h.injective hk ht hx hy he))
    (h.regular hk ht i),?_⟩
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact hij (congrArg Prod.fst (h.injective hk ht hx hy e.symm))

end Curve
end Brunnian
