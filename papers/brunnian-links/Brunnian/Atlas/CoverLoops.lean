module

public import Brunnian.Atlas.CoverModels

/-!
# The precise change of basing on the covering subgroup

The isomorphisms of groups come from the chosen homeomorphisms and
paths. For any source path, the two paths in the target are chosen
compatibly with the given basing of the embedded map. This keeps
track of images as actual subgroups, even for a nonnormal cover.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function CategoryTheory FundamentalGroupoid

namespace Matched

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

theorem map_conj (f : C(E,F)) {x y : E} (a : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y) (g : FundamentalGroup E x) :
    ((FundamentalGroupoid.map f).mapIso a).conj (FundamentalGroup.map f x g) =
      FundamentalGroup.map f y (a.conj g) :=
  congrArg End.of ((FundamentalGroupoid.map f).map_conj a g).symm

theorem transport {f g : C(E,F)} (e : f = g) (x : E) :
    ∃ a : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (g x),
      ∀ t, a.conj (FundamentalGroup.map f x t) = FundamentalGroup.map g x t := by
  subst g
  exact ⟨Iso.refl _,fun t => Iso.refl_conj _⟩

end Matched

namespace Realization

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {x : E} {y : F}

def basedLoops (a : FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x) :
    P.body.π ≃* FundamentalGroup E x :=
  (Matched.via P.identify P.body.base).trans a.conj

/-- The square commutes for the prescribed path from the embedded
source basepoint to x. The induced target path is part of the result. -/
theorem based_induced (f : C(E,F)) {u : V → V} {φ : P.body.π →* Q.body.π}
    (hi : Induces P.body Q.body u φ) (h : ∀ z, u (P.point z) = Q.point (f z))
    (a : FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x) :
    ∃ b : FundamentalGroupoid.mk (Q.identify Q.body.base) ≅ FundamentalGroupoid.mk (f x),
      ∀ g, Q.basedLoops b (φ g) = FundamentalGroup.map f x (P.basedLoops a g) := by
  obtain ⟨v,hv,e,he⟩ := hi
  let i : C(P.body.pts,E) := ⟨P.identify,P.identify.continuous⟩
  let j : C(Q.body.pts,F) := ⟨Q.identify,Q.identify.continuous⟩
  have eq : j.comp v = f.comp i := by
    apply ContinuousMap.ext
    intro w
    apply Q.inj
    change Q.point (Q.identify (v w)) = Q.point (f (P.identify w))
    rw [← h,point,point,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,hv]
  obtain ⟨c,hc⟩ := Matched.transport eq P.body.base
  let d : FundamentalGroupoid.mk Q.body.base ≅ FundamentalGroupoid.mk (v P.body.base) :=
    e.symm
  let l := (FundamentalGroupoid.map j).mapIso d
  let r := (FundamentalGroupoid.map f).mapIso a
  refine ⟨l ≪≫ c ≪≫ r,fun g => ?_⟩
  have cut : d.conj (φ g) = FundamentalGroup.map v P.body.base g :=
    (congrArg e.symm.conj (he g).symm).trans (Iso.symm_self_conj e _)
  let w := FundamentalGroup.map j Q.body.base (φ g)
  have left : l.conj w = FundamentalGroup.map (j.comp v) P.body.base g :=
    (Matched.map_conj j d (φ g)).trans
      ((congrArg (FundamentalGroup.map j (v P.body.base)) cut).trans
        (Matched.action_comp v j P.body.base g))
  have eq' := ((congrArg c.conj left).trans (hc g)).trans
    (Matched.action_comp i f P.body.base g).symm
  exact (Iso.trans_conj l (c ≪≫ r) w).trans
    ((Iso.trans_conj c r _).trans ((congrArg r.conj eq').trans
      (Matched.map_conj f a (FundamentalGroup.map i P.body.base g))))

section Covers
variable {A : Atlas 4 E} {B : Atlas 4 F} (P : Realization A) (Q : Realization B)
    (p : A.Covering B) (q : Cover P.body Q.body)

/-- The π₁-square and the exact image of the subgroup under its target
isomorphism. The point downstairs may be given by an equality. -/
theorem cover_subgroup (h : ∀ z, q.f (P.point z) = Q.point (p.f z))
    (a : FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x) (hx : p.f x = y) :
    ∃ b : FundamentalGroupoid.mk (Q.identify Q.body.base) ≅ FundamentalGroupoid.mk y,
      (∀ g, Q.basedLoops b (q.π g) = p.πAt hx (P.basedLoops a g)) ∧
      q.π.range.map (Q.basedLoops b).toMonoidHom = (p.πAt hx).range := by
  subst y
  rw [Atlas.Covering.πAt,Branched.map_of_rfl]
  obtain ⟨b,hb⟩ := P.based_induced Q p.f q.induced h a
  exact ⟨b,hb,Matched.map_range _ _ hb⟩

theorem realizeCover_subgroup (a : FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x) (hx : p.f x = y) :
    ∃ b : FundamentalGroupoid.mk (Q.identify Q.body.base) ≅ FundamentalGroupoid.mk y,
      (P.realizeCover Q p).π.range.map (Q.basedLoops b).toMonoidHom = (p.πAt hx).range := by
  obtain ⟨b,_,e⟩ := P.cover_subgroup Q p _ (P.realizeCover_apply Q p) a hx
  exact ⟨b,e⟩

theorem recoverCover_subgroup (a : FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x)
    (hx : (P.recoverCover Q q).f x = y) :
    ∃ b : FundamentalGroupoid.mk (Q.identify Q.body.base) ≅ FundamentalGroupoid.mk y,
      q.π.range.map (Q.basedLoops b).toMonoidHom = ((P.recoverCover Q q).πAt hx).range := by
  obtain ⟨b,_,e⟩ := P.cover_subgroup Q _ q (P.recoverCover_apply Q q) a hx
  exact ⟨b,e⟩

end Covers
end Realization
end Brunnian.Classifying
