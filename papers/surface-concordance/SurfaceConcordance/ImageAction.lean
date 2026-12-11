import SurfaceConcordance.ImageCircles

/-! Detect the outer automorphism from an actual free homotopy. No
normality assumption on the surface cover enters the proof. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]

/-- Baer's injectivity, including orientation-reversing homeomorphisms
and the torus. Farb–Margalit, Theorem 8.1. -/
axiom External.baer_isotopy [ChartedSpace (Euc 2) S] [T2Space S]
    [CompactSpace S] [SecondCountableTopology S] [ConnectedSpace S]
    (v : S) (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (φ : S ≃ₜ S) (b : Path v (φ v)) (a : FundamentalGroup S v)
    (inner : ∀ k, surfaceHom (homeoMap φ) v b k = a⁻¹ * k * a) :
    ∃ H : (homeoMap φ).Homotopy (ContinuousMap.id S),
      ∀ t, ∃ u : S ≃ₜ S, ∀ z, H (t,z) = u z

namespace Geometric
variable {F G : C(S,E)} (v : S)

theorem conjugate_eval (H : F.Homotopy G) (a : FundamentalGroup S v) :
    (FundamentalGroup.map F v a).asHom ≫ FundamentalGroupoid.fromPath ⟦H.evalAt v⟧ =
      FundamentalGroupoid.fromPath ⟦H.evalAt v⟧ ≫ (FundamentalGroup.map G v a).asHom := by
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have e := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H q)
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.mk_map,hq] at e
  exact e

/-- The comparison loop follows the first homotopy, then the chosen path
on the terminal surface, and returns along the second homotopy. -/
def comparisonLoop (φ : S ≃ₜ S) (H : F.Homotopy G)
    (K : F.Homotopy (G.comp (homeoMap φ))) (b : Path v (φ v)) :
    FundamentalGroup E (F v) :=
  .of (FundamentalGroupoid.fromPath ⟦H.evalAt v⟧ ≫
    (FundamentalGroupoid.map G).map (FundamentalGroupoid.fromPath ⟦b⟧) ≫
    inv (FundamentalGroupoid.fromPath ⟦K.evalAt v⟧))

theorem image_conjugacy (φ : S ≃ₜ S) (H : F.Homotopy G)
    (K : F.Homotopy (G.comp (homeoMap φ))) (b : Path v (φ v)) (k : FundamentalGroup S v) :
    FundamentalGroup.map F v (surfaceHom (homeoMap φ) v b k) =
    (comparisonLoop v φ H K b)⁻¹ * FundamentalGroup.map F v k * comparisonLoop v φ H K b := by
  let t := FundamentalGroupoid.fromPath ⟦H.evalAt v⟧
  let d := (FundamentalGroupoid.map G).map (FundamentalGroupoid.fromPath ⟦b⟧)
  let u := FundamentalGroupoid.fromPath ⟦K.evalAt v⟧
  let r := surfaceHom (homeoMap φ) v b k
  have nat : (FundamentalGroup.map F v r).asHom ≫ t =
      t ≫ (FundamentalGroup.map G v r).asHom := conjugate_eval v H r
  have step : (FundamentalGroup.map F v k).asHom ≫ u =
      u ≫ (FundamentalGroup.map (G.comp (homeoMap φ)) v k).asHom := conjugate_eval v K k
  have e : (FundamentalGroup.map G v r).asHom =
      d ≫ (FundamentalGroup.map (G.comp (homeoMap φ)) v k).asHom ≫ inv d := by
    change (FundamentalGroupoid.map G).map
      (FundamentalGroupoid.fromPath ⟦b⟧ ≫ (FundamentalGroup.map (homeoMap φ) v k).asHom ≫
        inv (FundamentalGroupoid.fromPath ⟦b⟧)) = _
    rw [Functor.map_comp,Functor.map_comp,Functor.map_inv]
    have hk : (FundamentalGroupoid.map G).map ((FundamentalGroup.map (homeoMap φ) v k).asHom) =
        (FundamentalGroup.map (G.comp (homeoMap φ)) v k).asHom := by
      change (k.asHom.map (homeoMap φ)).map G = k.asHom.map (G.comp (homeoMap φ))
      rw [Path.Homotopic.Quotient.map_comp]
    rw [hk]
    rfl
  rw [mul_assoc,eq_inv_mul_iff_mul_eq]
  apply End.ext
  change (FundamentalGroup.map F v r).asHom ≫ t ≫ d ≫ inv u =
    (t ≫ d ≫ inv u) ≫ (FundamentalGroup.map F v k).asHom
  apply (cancel_mono u).mp
  rw [← Category.assoc (FundamentalGroup.map F v r).asHom t,nat, e]
  simp only [Category.assoc,IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id,step]

theorem inner_of_lift (φ : S ≃ₜ S) (H : F.Homotopic G)
    (K : F.Homotopic (G.comp (homeoMap φ))) (b : Path v (φ v))
    (bij : Function.Bijective (FundamentalGroup.map F v)) :
    ∃ a : FundamentalGroup S v, ∀ k, surfaceHom (homeoMap φ) v b k = a⁻¹ * k * a := by
  obtain ⟨H⟩ := H
  obtain ⟨K⟩ := K
  obtain ⟨a,ha⟩ := bij.2 (comparisonLoop v φ H K b)
  refine ⟨a,fun k => bij.1 ?_⟩
  rw [map_mul,map_mul,map_inv,ha]
  exact image_conjugacy v φ H K b k

end Geometric
end SurfaceConcordance
