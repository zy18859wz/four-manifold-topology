module

public import Brunnian.Framing.Compact
public import Brunnian.Framing.Classification

/-!
# Lifting comparison paths and realizing the positive meridians

Paths lift here up to homotopy when the induced map of fundamental
groups is surjective. This gives actual choices of basings on the
compact exterior for the oriented normal generators.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open scoped ContinuousMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {L : Link n m}

/-- Homotopy naturality with the change of basepoint recorded explicitly. -/
theorem compare_actions {f g : C(X,Y)} (h : f.Homotopic g) {x : X} {y : Y}
    (p : mk (g x) ≅ mk y) :
    ∃ q : mk (f x) ≅ mk y, basedAction f q = basedAction g p := by
  let e := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso h.some)
  refine ⟨e.app (mk x) ≪≫ p,MonoidHom.ext (fun v => ?_)⟩
  change (e.app (mk x) ≪≫ p).conj (FundamentalGroup.map f x v) =
    p.conj (FundamentalGroup.map g x v)
  erw [Iso.trans_conj]
  apply congrArg p.conj
  apply End.ext
  change e.inv.app (mk x) ≫ (FundamentalGroupoid.map f).map v.asHom ≫ e.hom.app (mk x) =
    (FundamentalGroupoid.map g).map v.asHom
  rw [← Category.assoc,← e.inv.naturality,Category.assoc]
  erw [e.inv_hom_id_app,Category.comp_id]

theorem lift_comparison {f : C(X,Y)} {a b : X} {z : Y}
    {q : mk (f b) ≅ mk z} (h : Surjective (basedAction f q))
    (r : mk (f a) ≅ mk z) (s : Path b a) :
    ∃ β : Path b a, (FundamentalGroupoid.map f).mapIso (basing β) ≪≫ q = r := by
  let F := FundamentalGroupoid.map f
  have hs : Surjective (FundamentalGroup.map f b) := by
    intro v
    obtain ⟨w,hw⟩ := h (q.conj v)
    exact ⟨w,q.conj.injective hw⟩
  let p := basing s
  let k : mk (f b) ≅ mk (f b) := (F.mapIso p).symm ≪≫ r ≪≫ q.symm
  obtain ⟨w,hw⟩ := hs (End.of k.hom)
  let u := (Groupoid.isoEquivHom (mk b) (mk b)).symm w.asHom
  have hu : F.mapIso u = k := Iso.ext (congrArg End.asHom hw)
  obtain ⟨β,hβ⟩ := basing_onto (p ≪≫ u)
  refine ⟨β,?_⟩
  change F.mapIso (basing β) ≪≫ q = r
  rw [hβ,Functor.mapIso_trans,hu]
  unfold k
  erw [Iso.trans_assoc,Iso.trans_assoc,Iso.trans_assoc,Iso.symm_self_id,Iso.trans_refl,
    ← Iso.trans_assoc,Iso.self_symm_id,Iso.refl_trans]

end Brunnian.Framing
