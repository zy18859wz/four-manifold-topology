module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Subpath

/-!
# Subdivision for arbitrary pointed spaces

Apply the based-arc argument of Bing.Subdivision to a continuous map
of an arbitrary space, subdividing in its source. A common set of
paths to the basepoint cancels at all intermediate vertices.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.WedgePi
open Set Function CategoryTheory FundamentalGroup unitInterval

variable {X : Type} [TopologicalSpace X] {b x y z : X}

def cls (p : Path b b) : FundamentalGroup X b :=
  fromPath (Path.Homotopic.Quotient.mk p)

theorem represent (g : FundamentalGroup X b) : ∃ p : Path b b, cls p = g := by
  obtain ⟨p,h⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨p,End.ext h⟩

variable (δ : ∀ x : X, Path x b)

def trace (p : Path x y) : FundamentalGroup X b :=
  cls ((δ x).symm.trans (p.trans (δ y)))

theorem trace_eq {u v : X} (p : Path x y) (q : Path u v) (h : ∀ t, p t = q t) :
    trace δ p = trace δ q := by
  have a : x = u := by simpa using h 0
  have c : y = v := by simpa using h 1
  subst u v
  exact congrArg (trace δ) (Path.ext (funext h))

theorem trace_homotopic {p q : Path x y} (h : p.Homotopic q) : trace δ p = trace δ q :=
  End.ext (Path.Homotopic.Quotient.eq.mpr
    ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _))))

open Path.Homotopic.Quotient in
theorem trace_mul (p : Path x y) (q : Path y z) :
    trace δ (p.trans q) = trace δ q * trace δ p := by
  apply End.ext
  change mk ((δ x).symm.trans ((p.trans q).trans (δ z))) =
    trans (mk ((δ x).symm.trans (p.trans (δ y)))) (mk ((δ y).symm.trans (q.trans (δ z))))
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk (δ y)) (symm _),trans_symm,refl_trans]

theorem trace_refl (x : X) : trace δ (Path.refl x) = 1 := by
  open Path.Homotopic.Quotient in
    apply End.ext
    change mk ((δ x).symm.trans ((Path.refl x).trans (δ x))) = Path.Homotopic.Quotient.refl b
    rw [mk_trans,mk_trans,mk_refl,refl_trans,mk_symm,symm_trans]

theorem trace_cls (h : δ b = Path.refl b) (p : Path b b) : trace δ p = cls p := by
  unfold trace
  rw [h]
  apply End.ext
  open Path.Homotopic.Quotient in
    change mk ((Path.refl b).symm.trans (p.trans (Path.refl b))) = mk p
    rw [Path.refl_symm,mk_trans,mk_trans,mk_refl,trans_refl,refl_trans]

theorem subdivision {κ : Type} (F : C(X,X)) (H : Subgroup (FundamentalGroup X b))
    (U : κ → Set X) (o : ∀ i, IsOpen (U i)) (cov : ∀ z, ∃ i, z ∈ U i)
    (small : ∀ i {u v : X} (q : Path u v), range q ⊆ U i → trace δ (q.map F.continuous) ∈ H)
    (p : Path x y) : trace δ (p.map F.continuous) ∈ H := by
  have hc : univ ⊆ ⋃ i, p ⁻¹' U i := fun t _ => mem_iUnion.mpr (cov (p t))
  obtain ⟨t,t₀,tm,⟨n,tn⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (o i).preimage p.continuous) hc
  have step (k : ℕ) : trace δ ((p.subpath (t 0) (t k)).map F.continuous) ∈ H := by
    induction k with
    | zero =>
      rw [Path.subpath_self]
      change trace δ (Path.refl (F (p (t 0)))) ∈ H
      rw [trace_refl]
      exact H.one_mem
    | succ k ih =>
      obtain ⟨i,hi⟩ := sub k
      have h : range (p.subpath (t k) (t (k+1))) ⊆ U i := by
        rw [Path.range_subpath_of_le _ _ _ (tm (Nat.le_succ k))]
        exact image_subset_iff.mpr hi
      have v := (show ((p.subpath (t 0) (t k)).trans
        (p.subpath (t k) (t (k+1)))).Homotopic (p.subpath (t 0) (t (k+1))) from
        ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩).map F
      rw [← trace_homotopic δ v,Path.map_trans,trace_mul]
      exact H.mul_mem (small i _ h) ih
  have e := step n
  rw [t₀,tn n le_rfl] at e
  have eq : trace δ ((p.subpath 0 1).map F.continuous) = trace δ (p.map F.continuous) := by
    apply trace_eq
    intro t
    rw [Path.subpath_zero_one]
    rfl
  exact eq ▸ e

end Brunnian.Bouquet.WedgePi
