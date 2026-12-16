module

public import Brunnian.Bouquet.WedgePiSubdivision

/-!
# Generation by summand loops

A homotopy fixing the common point collapses a neighborhood of it while
preserving each summand. Subdivision in the source of this homotopy
reduces every loop to a finite product of loops in the summands.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.WedgePi
open Set Function unitInterval FundamentalGroup CategoryTheory

variable {X : Type} [TopologicalSpace X] {b : X} {κ : Type}

structure Axes (b : X) (κ : Type) where
  part : κ → Set X
  base : ∀ i, b ∈ part i
  conn : ∀ i, IsPathConnected (part i)
  sector : ∀ i, IsOpen (part i \ {b})
  unique : ∀ x, x ≠ b → ∃! i, x ∈ part i

namespace Axes
variable (D : Axes b κ)

theorem paths :
    ∃ δ : ∀ x : X, Path x b, δ b = Path.refl b ∧
      ∀ x i, x ∈ D.part i → range (δ x) ⊆ D.part i := by
  have e (x) : ∃ p : Path x b, (x = b → ∀ s, p s = b) ∧
      ∀ i, x ∈ D.part i → range p ⊆ D.part i := by
    by_cases h : x = b
    · subst x
      exact ⟨Path.refl b,fun _ _ => rfl,fun i _ => range_subset_iff.mpr fun _ => D.base i⟩
    obtain ⟨i,hi,u⟩ := D.unique x h
    obtain ⟨p,hp⟩ := (D.conn i).joinedIn x hi b (D.base i)
    refine ⟨p,fun a => (h a).elim,fun j hj => ?_⟩
    rw [u j hj]
    exact range_subset_iff.mpr hp
  choose δ h k using e
  exact ⟨δ,Path.ext (funext (h b rfl)),k⟩

include D in
theorem connected : PathConnectedSpace X := by
  obtain ⟨δ,_⟩ := D.paths
  exact ⟨⟨b⟩,fun x y => ⟨(δ x).trans (δ y).symm⟩⟩

theorem generated (F : C(I × X,X)) (start : ∀ x, F (0,x) = x)
    (point : ∀ t, F (t,b) = b) (keeps : ∀ i x, x ∈ D.part i → F (1,x) ∈ D.part i)
    (U : Set X) (o : IsOpen U) (ub : b ∈ U) (kills : ∀ x ∈ U, F (1,x) = b)
    (H : Subgroup (FundamentalGroup X b))
    (localH : ∀ i (p : Path b b), range p ⊆ D.part i → cls p ∈ H) :
    ∀ g, g ∈ H := by
  obtain ⟨δ,r,δpart⟩ := D.paths
  let V : Option κ → Set X
    | none => U
    | some i => D.part i \ {b}
  have op : ∀ i, IsOpen (V i)
    | none => o
    | some i => D.sector i
  have cov (x : X) : ∃ i, x ∈ V i := by
    by_cases h : x = b
    · exact ⟨none,h ▸ ub⟩
    obtain ⟨i,hi,_⟩ := D.unique x h
    exact ⟨some i,hi,h⟩
  let f : C(X,X) := ⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have small (i) {x y : X} (p : Path x y) (hp : range p ⊆ V i) :
      trace δ (p.map f.continuous) ∈ H := by
    cases i with
    | none =>
      have e : trace δ (p.map f.continuous) = trace δ (Path.refl b) :=
        trace_eq _ _ _ fun t => kills _ (hp (mem_range_self t))
      rw [e,trace_refl]
      exact H.one_mem
    | some i =>
      have a : range (p.map f.continuous) ⊆ D.part i :=
        range_subset_iff.mpr fun t => keeps i _ (hp (mem_range_self t)).1
      apply localH i
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      exact union_subset (δpart (f x) i (a ⟨0,(p.map f.continuous).source⟩))
        (union_subset a (δpart (f y) i (a ⟨1,(p.map f.continuous).target⟩)))
  intro g
  obtain ⟨p,rfl⟩ := represent g
  let q : Path b b :=
    ⟨(p.map f.continuous).toContinuousMap,
      (p.map f.continuous).source.trans (point 1),(p.map f.continuous).target.trans (point 1)⟩
  have h : p.Homotopic q := by
    refine ⟨⟨⟨⟨fun z => F (z.1,p z.2),
      F.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩,
      fun t => start (p t),fun _ => rfl⟩,?_⟩⟩
    intro u t ht
    change F (u,p t) = p t
    rcases ht with a|a
    · subst t;rw [p.source,point]
    · change t = 1 at a
      subst t;rw [p.target,point]
  have e := subdivision δ f H V op cov small p
  rwa [trace_eq δ (p.map f.continuous) q (fun _ => rfl),← trace_homotopic δ h,trace_cls δ r] at e

end Axes
end Brunnian.Bouquet.WedgePi
