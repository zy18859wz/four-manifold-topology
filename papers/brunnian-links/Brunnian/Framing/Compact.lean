module

public import Brunnian.Framing.Basings

/-!
# The meridional isomorphism on the compact exterior

The exterior basepoint and every center of a normal fiber may be
prescribed. A single path is used to compare the induced map of the
exterior with the map of the whole complement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open scoped ContinuousMap

variable {n m : ℕ} {L : Link n m} (T : AppendixTube.Tubes L)

theorem lift_basing {x y : T.X} (s : mk (T.incl x) ≅ mk (T.incl y)) :
    ∃ β : Path y x, (FundamentalGroupoid.map T.incl).mapIso (basing β) = s := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv T.equiv
  let k : mk x ≅ mk y := F.fullyFaithfulFunctor.preimageIso s
  obtain ⟨β,h⟩ := basing_onto k
  refine ⟨β,?_⟩
  rw [h]
  apply Iso.ext
  exact F.fullyFaithfulFunctor.map_preimage s.hom

theorem compact_meridian (hn : 1 ≤ n) (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m))
    (b : T.X) (i : Fin m) (u : S n) {y : L.Complement} (p : mk (T.incl b) ≅ mk y)
    {μ : FundamentalGroup L.Complement y} (hμ : L.IsMeridian y i μ) :
    ∃ β : Path b (T.face i (u,1)),
      Signed (basedAction T.incl p ((basing β).conj (loopClass (T.meridian i u)))) μ := by
  obtain ⟨k,hk⟩ := match_normal T hn i u (joined_of_wedge hn w y _).somePath hμ
  obtain ⟨β,hβ⟩ := lift_basing T (x := T.face i (u,1)) (y := b) (k ≪≫ p.symm)
  refine ⟨β,?_⟩
  let a := T.face i
  have e := action_comp a T.incl (basing β) p (normal u)
  have e' : (FundamentalGroupoid.map T.incl).mapIso (basing β) ≪≫ p = k := by
    erw [hβ,Iso.trans_assoc,Iso.symm_self_id,Iso.trans_refl]
  erw [e'] at e
  exact e ▸ hk

theorem compact_map (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m))
    (b : T.X) (u : Fin m → S n) :
    ∃ q : mk ((d.f.comp T.incl) b) ≅ mk (vertex m),
      Bijective (basedAction (d.f.comp T.incl) q) ∧
      ∀ i, ∃ β : Path b (T.face i (u i,1)),
        Signed (basedAction (d.f.comp T.incl) q ((basing β).conj (loopClass (T.meridian i (u i)))))
          (loopClass (roseLoop i)) := by
  let p := basing (joined_of_wedge hn w d.b (T.incl b)).somePath
  let q := (FundamentalGroupoid.map d.f).mapIso p ≪≫ eqToIso (congrArg mk d.base)
  have h (v : FundamentalGroup T.X b) :
      basedAction (d.f.comp T.incl) q v = mapOfEq d.f d.base (basedAction T.incl p v) :=
    action_comp T.incl d.f p (eqToIso (congrArg mk d.base)) v
  refine ⟨q,?_,fun i => ?_⟩
  · rw [show ⇑(basedAction (d.f.comp T.incl) q) =
        (mapOfEq d.f d.base) ∘ (basedAction T.incl p) from funext h]
    exact (d.isomorphism hn w).comp (p.conj.bijective.comp (T.π b).bijective)
  obtain ⟨μ,hμ,e⟩ := d.letter i
  obtain ⟨β,hβ⟩ := compact_meridian T hn w b i (u i) p hμ
  exact ⟨β,by rw [h]; exact (hβ.map (mapOfEq d.f d.base)).trans (.inl e)⟩

theorem compact_basis (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m))
    (b : T.X) (u : Fin m → S n) :
    ∃ (q : mk ((d.f.comp T.incl) b) ≅ mk (vertex m))
        (e : FreeGroup (Fin m) ≃* FundamentalGroup T.X b),
      (∀ i, basedAction (d.f.comp T.incl) q (e (FreeGroup.of i)) = loopClass (roseLoop i)) ∧
      ∀ i, ∃ β : Path b (T.face i (u i,1)),
        Signed (e (FreeGroup.of i)) ((basing β).conj (loopClass (T.meridian i (u i)))) := by
  obtain ⟨q,hq,h⟩ := compact_map T d hn w b u
  obtain ⟨χ,hχ⟩ := rose_basis m
  let φ := MulEquiv.ofBijective (basedAction (d.f.comp T.incl) q) hq
  let e := χ.symm.trans φ.symm
  have v (i) : φ (e (FreeGroup.of i)) = loopClass (roseLoop i) := by
    change φ (φ.symm (χ.symm (FreeGroup.of i))) = _
    rw [φ.apply_symm_apply]
    exact χ.symm_apply_eq.mpr (hχ i).symm
  refine ⟨q,e,v,fun i => ?_⟩
  obtain ⟨β,hβ⟩ := h i
  exact ⟨β,(Signed.map_iff φ).mp ((show Signed _ _ from Or.inl (v i)).trans hβ.symm)⟩

end Brunnian.Framing
