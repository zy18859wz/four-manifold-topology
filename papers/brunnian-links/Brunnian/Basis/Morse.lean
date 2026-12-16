module

public import Brunnian.Geometry.Cover
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Morse charts and their pullback through a finite covering

A noncritical chart is linear in its first coordinate. An index-`k` chart
uses the signed sum of squares, with critical value `k`. The covering map
therefore preserves the index at each point, and the corresponding finite
counts are multiplied by its degree.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace Morse

variable {X Y U W : Region} {f : V → V}

/-- Restrict the target of a diffeomorphism to the indicated relatively open set. -/
theorem restrict_target (hf : IsDiff f X Y) (hW : IsOpen W) :
    ∃ A : Region, IsOpen A ∧ (∀ x ∈ X, x ∈ A ↔ f x ∈ W) ∧ IsDiff f (X ∩ A) (Y ∩ W) := by
  have h : IsOpen ((X.domRestrict f) ⁻¹' W) := hW.preimage hf.smooth.continuousOn.domRestrict
  obtain ⟨A, hA, e⟩ := isOpen_induced_iff.mp h
  have he (x : V) (hx : x ∈ X) : x ∈ A ↔ f x ∈ W :=
    Set.ext_iff.mp e ⟨x, hx⟩
  refine ⟨A, hA, he, ⟨hf.toIsEmb.restrict inter_subset_left ?_, ?_⟩⟩
  · exact fun x hx => ⟨hf.maps hx.1, (he x hx.1).mp hx.2⟩
  · rintro y ⟨hy, hyW⟩
    obtain ⟨x, hx, rfl⟩ := hf.onto hy
    exact ⟨x, ⟨hx, (he x hx).mpr hyW⟩, rfl⟩

/-- Restrict the source, retaining a relatively open target. -/
theorem restrict_source (hf : IsDiff f X Y) (hU : IsOpen U) :
    ∃ B : Region, IsOpen B ∧ IsDiff f (X ∩ U) (Y ∩ B) := by
  obtain ⟨g, hg, hgf, hfg⟩ := hf.inverse_exists
  obtain ⟨B, hB, e, _⟩ := restrict_target hg hU
  refine ⟨B, hB, ⟨hf.toIsEmb.restrict inter_subset_left ?_, ?_⟩⟩
  · intro x hx
    exact ⟨hf.maps hx.1, (e _ (hf.maps hx.1)).mpr (by rw [hgf hx.1]; exact hx.2)⟩
  · rintro y ⟨hy, hyB⟩
    exact ⟨g y, ⟨hg.maps hy, (e _ hy).mp hyB⟩, hfg hy⟩

/-- Self-indexing critical chart, or a submersion chart when the index is `none`. -/
def form (atCenter : ℝ) (k : Option (Fin 5)) (z : V) : ℝ :=
  match k with
  | none => atCenter + z 0
  | some i => (i.val : ℝ) + squareSum i.val 4 z - squareSum 0 i.val z

def NormalAt (X : Region) (h : V → ℝ) (x : V) (k : Option (Fin 5)) : Prop :=
  ∃ U W : Region, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧
    ∃ c : V → V, IsDiff c (X ∩ U) (plane 4 ∩ W) ∧ c x = 0 ∧
      ∀ y ∈ X ∩ U, h y = form (h x) k (c y)

theorem NormalAt.pull {h : V → ℝ} {x : V} {k : Option (Fin 5)}
    (hy : NormalAt Y h (f x) k) (hf : LocalDiffOn f X Y) (hx : x ∈ X) :
    NormalAt X (h ∘ f) x k := by
  obtain ⟨U, W, hU, hW, hxU, hloc⟩ := hf x hx
  obtain ⟨P, Q, hP, hQ, hfxP, c, hc, hcx, hmodel⟩ := hy
  obtain ⟨A, hA, heA, hfA⟩ := restrict_target hloc hP
  obtain ⟨B, hB, hcB⟩ := restrict_source hc hW
  have hxA := (heA x ⟨hx, hxU⟩).mpr hfxP
  rw [inter_right_comm Y W P] at hfA
  refine ⟨U ∩ A, Q ∩ B, hU.inter hA, hQ.inter hB, ⟨hxU, hxA⟩, c ∘ f, ?_, hcx, ?_⟩
  · rw [← inter_assoc, ← inter_assoc]
    exact hcB.comp hfA
  · rintro y ⟨hy, hyU, hyA⟩
    exact hmodel _ (hfA.maps ⟨⟨hy, hyU⟩, hyA⟩).1

/-- A self-indexing Morse function on a closed four-dimensional domain. -/
structure Atlas (X : Region) where
  height : V → ℝ
  index : V → Option (Fin 5)
  normal : ∀ x ∈ X, NormalAt X height x (index x)

abbrev Atlas.Critical (F : Atlas X) (k : Fin 5) := {x : X // F.index x.val = some k}

def Atlas.Count (F : Atlas X) (k : Fin 5) (n : ℕ) : Prop := Nonempty (F.Critical k ≃ Fin n)

/-- The ordered counts of critical indices 0, 1, 3 and 4, excluding index 2. -/
structure Atlas.Counts (F : Atlas X) (a b c e : ℕ) : Prop where
  bottom : F.Count 0 a
  lower : F.Count 1 b
  noMiddle : ∀ x ∈ X, F.index x ≠ some 2
  upper : F.Count 3 c
  top : F.Count 4 e

variable {A B : Four} (q : Cover A B) (F : Atlas B.pts)

def pull : Atlas A.pts where
  height := F.height ∘ q.f
  index := F.index ∘ q.f
  normal _ hx := (F.normal _ (q.maps hx)).pull q.localDiff hx

/-- The set of lifted critical points is the disjoint union of the actual fibers. -/
def criticalFiber (k : Fin 5) :
    (pull q F).Critical k ≃ Σ y : F.Critical k, q.Fiber y.val where
  toFun x := ⟨⟨⟨q.f x.val.val, q.maps x.val.property⟩, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun t := ⟨t.2.val, by
    change F.index (q.f t.2.val.val) = some k
    rw [t.2.property]
    exact t.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨y, hy⟩, hk⟩, ⟨⟨x, hx⟩, hxy⟩⟩
    change q.f x = y at hxy
    subst y
    rfl

theorem count_pull {d n : ℕ} (hq : q.Degree d) {k : Fin 5} (hc : F.Count k n) :
    (pull q F).Count k (d * n) := by
  obtain ⟨e⟩ := hc
  let sheets (y : B.pts) : q.Fiber y ≃ Fin d := by
    let : Finite (q.Fiber y) := (hq y).1
    let : Fintype (q.Fiber y) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (hq y).2])
  let f : (Σ y : F.Critical k, q.Fiber y.val) ≃ F.Critical k × Fin d :=
    Equiv.sigmaEquivProdOfEquiv fun y => sheets y.val
  exact ⟨(criticalFiber q F k).trans (f.trans ((Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (.refl _) e).trans finProdFinEquiv)))⟩

theorem counts_pull {d a b c e : ℕ} (hq : q.Degree d) (hc : F.Counts a b c e) :
    (pull q F).Counts (d * a) (d * b) (d * c) (d * e) :=
  ⟨count_pull q F hq hc.bottom, count_pull q F hq hc.lower,
    fun _ hx => hc.noMiddle _ (q.maps hx), count_pull q F hq hc.upper,
    count_pull q F hq hc.top⟩

end Morse
end Brunnian
