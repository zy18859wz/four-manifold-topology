import ClassicalKnotInputs
import Mathlib.GroupTheory.Finiteness

/-! The rank of the abelianization obstructs an infinite-index embedding of
a knot group. The only fact about infinite-sheeted hyperbolic covers used
below is formulated for all finitely generated nonsolvable subgroups. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex

/-- The integral rank of the abelianization. For a finitely generated
group this is the ordinary first Betti number. -/
def firstBetti (G : Type*) [Group G] : ℕ :=
  Module.finrank ℤ (Additive (Group.Abelianization G))

theorem firstBetti_one {G : Type*} [Group G]
    (e : Group.Abelianization G ≃* Multiplicative ℤ) : firstBetti G = 1 := by
  let E : Additive (Group.Abelianization G) ≃+ ℤ := e.toAdditive
  exact E.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)

/-- Scott-core negativity and Poincaré–Lefschetz duality give this numerical
bound on first homology, independently of any source knot or monomorphism. -/
def InfiniteIndexBetti (F : Type*) [Group F] : Prop :=
  ∀ H : Subgroup F, Group.FG H → ¬Group.IsSolvable H →
    ¬H.FiniteIndex → 2 ≤ firstBetti H

/-- A compact orientable core with nonspherical boundary components, one
of genus at least two, has negative Euler characteristic. The equation is
the Euler formula for doubling the core, using its actual group Betti rank
in degree one. -/
theorem betti_of_core {G : Type*} [Group G] {n b₂ : ℕ} (genus : Fin n → ℕ)
    (noSphere : ∀ i, 1 ≤ genus i) (large : ∃ i, 2 ≤ genus i)
    (euler : 2 * (1 - (firstBetti G : ℤ) + b₂) =
      ∑ i, (2 - 2 * (genus i : ℤ))) : 2 ≤ firstBetti G := by
  obtain ⟨j,hj⟩ := large
  have nonpos (i : Fin n) : 2 - 2 * (genus i : ℤ) ≤ 0 := by
    have := noSphere i
    omega
  have negative : (∑ i, (2 - 2 * (genus i : ℤ))) < 0 :=
    Finset.sum_neg' (fun i _ => nonpos i) ⟨j, Finset.mem_univ j, by omega⟩
  omega

/-- Transport the abelianization through the injection onto its image. -/
theorem finiteIndex {K F : Type*} [Group K] [Group F] (fg : Group.FG K)
    (ns : ¬Group.IsSolvable K) (ab : Group.Abelianization K ≃* Multiplicative ℤ)
    (bound : InfiniteIndexBetti F) (f : K →* F) (inj : Injective f) : f.range.FiniteIndex := by
  by_contra hi
  letI := fg
  let e := MonoidHom.ofInjective inj
  have hf : Group.FG f.range := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hn : ¬Group.IsSolvable f.range := by
    intro h
    letI := h
    exact ns (Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  have h := bound f.range hf hn hi
  have rank := firstBetti_one (e.symm.abelianizationCongr.trans ab)
  omega

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}

/-- Finite covers multiply volume. The first three fields contain no
homomorphism between a pair of knot groups. -/
structure Laws (hyperbolic : ClassicalKnot → Prop) (vol : ClassicalKnot → ℝ)
    (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) : Prop where
  fg : ∀ A : Covered o₁ o₃, hyperbolic A.knot → Group.FG A.group
  bound : ∀ B : Covered o₁ o₃, hyperbolic B.knot → InfiniteIndexBetti B.group
  positive : ∀ B : Covered o₁ o₃, hyperbolic B.knot → 0 < vol B.knot
  finiteCover : ∀ A B : Covered o₁ o₃, hyperbolic A.knot → hyperbolic B.knot →
    ∀ f : A.group →* B.group, Injective f → f.range.FiniteIndex →
      vol A.knot = (f.range.index : ℝ) * vol B.knot

theorem Laws.excludes {hyperbolic : ClassicalKnot → Prop} {vol : ClassicalKnot → ℝ}
    (laws : Laws hyperbolic vol o₁ o₃) (A B : Covered o₁ o₃)
    (a : hyperbolic A.knot) (b : hyperbolic B.knot) (ns : ¬Group.IsSolvable A.group)
    (larger : vol A.knot < vol B.knot) : ¬∃ f : A.group →* B.group, Injective f := by
  rintro ⟨f,inj⟩
  letI := finiteIndex (laws.fg A a) ns (A.cover.markedAbelianization (A.cover.atPoint A.base))
    (laws.bound B b) f inj
  have d : (1 : ℝ) ≤ f.range.index := by exact_mod_cast f.range.index_pos
  have le : vol B.knot ≤ (f.range.index : ℝ) * vol B.knot :=
    le_mul_of_one_le_left (laws.positive B b).le d
  exact larger.not_ge ((laws.finiteCover A B a b f inj inferInstance).symm ▸ le)

end EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.firstBetti_one
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.betti_of_core
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.finiteIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.Laws.excludes
