module

public import Brunnian.Atlas.Boundary
public import Brunnian.Atlas.Loops

/-!
# Realization of an embedding together with its fundamental group map

An embedding can be transferred in either direction. The comparison
retains a commutative square on points and a commutative square on
based groups, including for arbitrary independently chosen basepoints.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

namespace Realization
variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {s : Set E} {t : Set F} {f : E → F} {a : V → V}

theorem full_embedding_iff (f : C(E,F)) (h : ∀ x, a (P.point x) = Q.point (f x)) :
    A.Embedding B f univ univ ↔ IsEmb a P.body.pts Q.body.pts := by
  rw [← P.full,← Q.full]
  exact P.emb_iff Q (fun x _ => h x)

theorem match_loops (f : C(E,F)) (i : Emb P.body Q.body)
    (h : ∀ x, i.f (P.point x) = Q.point (f x)) (x : E) :
    Matched (FundamentalGroup.map f x) i.π := by
  refine (Matched.square P.identify.symm Q.identify.symm f i.emb.map
    (fun y => Subtype.ext (h y).symm) x P.body.base).trans ?_
  exact Matched.induced i.emb.map (fun _ => rfl) i.induced

theorem realize (f : C(E,F)) (h : A.Embedding B f univ univ) :
    ∃ i : Emb P.body Q.body, (∀ x, i.f (P.point x) = Q.point (f x)) ∧
      ∀ x, Matched (FundamentalGroup.map f x) i.π := by
  let i := Emb.ofMap _ _ ((P.full_embedding_iff Q f (P.express_apply Q f)).mp h)
  exact ⟨i,P.express_apply Q f,P.match_loops Q f i (P.express_apply Q f)⟩

theorem recover (i : Emb P.body Q.body) :
    ∃ f : C(E,F), A.Embedding B f univ univ ∧
      (∀ x, i.f (P.point x) = Q.point (f x)) ∧
      ∀ x, Matched (FundamentalGroup.map f x) i.π := by
  let f : C(E,F) := ⟨Q.identify ∘ i.emb.map ∘ P.identify.symm,
    Q.identify.continuous.comp (i.emb.map.continuous.comp P.identify.symm.continuous)⟩
  have h (x : E) : i.f (P.point x) = Q.point (f x) := by
    change i.f (P.point x) =
      (Q.identify.symm (Q.identify (i.emb.map (P.identify.symm x)))).val
    rw [Homeomorph.symm_apply_apply]
    rfl
  exact ⟨f,(P.full_embedding_iff Q f h).mpr i.emb,h,P.match_loops Q f i h⟩

include P in
theorem nonempty : Nonempty E := ⟨P.identify P.body.base⟩

end Realization
end Brunnian.Classifying
