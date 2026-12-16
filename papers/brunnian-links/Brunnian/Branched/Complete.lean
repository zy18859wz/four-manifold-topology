module

public import Brunnian.Branched.Filling
public import Brunnian.Branched.Uniqueness

/-!
# The complete covering-link comparison

For any chosen cyclic branched map with the prescribed branch chart,
the full exterior, partial filling, and ordinary surgery comparisons
can all be realized at once. The equality after filling holds for
every word in the covering group, with the very same basings.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CoverGroups

variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d] {q v : V → V}

namespace Branched.Marked

theorem after (W : Marked D b i d q) {Y : Four}
    (j : Emb W.F.X Y) (l : FreeGroup (SheetLabel i d) ≃* Y.π)
    (h₀ : j.π (W.c (FreeGroup.of none)) = 1)
    (h₁ : ∀ t, j.π (W.c (FreeGroup.of (some t))) = l (FreeGroup.of t))
    (x : W.F.X.π) :
    ambientLift i d (l.symm (j.π x)) = ambientProjection i d (b.symm (W.p.π x)) := by
  let f := (ambientLift i d).comp (l.symm.toMonoidHom.comp (j.π.comp W.c.toMonoidHom))
  let g := (ambientProjection i d).comp
    (b.symm.toMonoidHom.comp (W.p.π.comp W.c.toMonoidHom))
  have he : f = g := by
    apply FreeGroup.ext_hom
    rintro (_|t)
    · simp [f,g,h₀,W.project,decode_none,powerLift_val]
    · simp [f,g,h₁,W.project,decode_some,liftedMeridian_val]
  obtain ⟨w,rfl⟩ := W.c.surjective x
  exact DFunLike.congr_fun he w

end Branched.Marked

variable [Finite ι]

/-- Keep the prescribed map and branch tube, including its parametrization. -/
theorem branched_of_map (H : Branched.Inputs) (b : FreeGroup ι ≃* D.X.π)
    (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic (sphere 4 \ D.u i '' int4 cap) handle)
    (a : CyclicBranched (D.u i) v q d) :
    ∃ B : BranchedLink D b i d, B.q = q ∧ B.F.u none = v := by
  obtain ⟨W,hW⟩ := Branched.marked_exists b H hb hE a
  obtain ⟨L,hL,⟨S⟩⟩ := Branched.lift_surgery H W.toFullSystem
  obtain ⟨j,l,hj,hs,hm,h₀,h₁⟩ := Branched.filling_basis W.F L H hL W.c W.marked
  have ht : LiftedTubes D i d q L.u := by
    rw [show L.u = fun t => W.F.u (some t) from funext hL]
    exact W.lifted
  exact ⟨⟨q,W.F,L,W.branch,ht,hL,W.preimage H.shapes,W.p,W.pMap,W.degree,W.range,
    W.c,W.marked,W.project,j,hj,hs,l,hm,W.after j l h₀ h₁,S⟩,rfl,hW⟩

/-- Existence with no prior choice of a cyclic branched map. -/
theorem branched_exists (H : Branched.Inputs) (b : FreeGroup ι ≃* D.X.π)
    (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic (sphere 4 \ D.u i '' int4 cap) handle)
    (hd : 2 ≤ d) : Nonempty (BranchedLink D b i d) := by
  obtain ⟨_,_,a⟩ := cyclic_branched_exists H.toModels (D.tubes.emb i) hE hd
  obtain ⟨B,_⟩ := branched_of_map H b hb hE a
  exact ⟨B⟩

end Brunnian
