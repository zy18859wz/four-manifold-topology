import SurfaceConcordance.QiaoProduct

/-! Identify the group used for a covering-space calculation with the
whiskered image of the bottom map. Compute the ordered label along paths
in the source itself. These comparisons do not require a normal cover. -/
noncomputable section
namespace SurfaceConcordance.Qiao
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S M E Y : Type*} [TopologicalSpace S] [TopologicalSpace M]
  [TopologicalSpace E] [TopologicalSpace Y] (p : C(E,Y)) (v : E)

theorem whiskered_range (F : C(S,E)) (s : S) (onto : Function.Surjective (FundamentalGroup.map F s))
    (ν : Path v (F s)) :
    HasWhiskeredImage p v (p.comp F) s (ν.map p.continuous) := by
  let a := FundamentalGroupoid.fromPath ⟦ν⟧
  let P := FundamentalGroupoid.map p
  have calcLoop (g : FundamentalGroup S s) :
      basedImageLoop p v (p.comp F) s (ν.map p.continuous) g =
        FundamentalGroup.map p v (.of (a ≫ (FundamentalGroup.map F s g).asHom ≫ inv a)) := by
    apply End.ext
    rw [basedImageLoop,map_comp]
    change P.map a ≫ P.map _ ≫ inv (P.map a) = P.map (_ ≫ _ ≫ _)
    rw [Functor.map_comp,Functor.map_comp,Functor.map_inv]
  ext g
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,(calcLoop k).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨b,hb⟩ := onto (.of (inv a ≫ k.asHom ≫ a))
    refine ⟨b,?_⟩
    rw [calcLoop,hb]
    congr 1
    apply End.ext
    simp

/-- Qiao's sheet paths. Each path in the cylinder starts at the bottom
basepoint. The common access path is traversed before that sheet path. -/
def sheetLabel (L : C(M,E)) (m : M) (ν : Path v (L m))
    {u w : M} (e : p (L u) = p (L w)) (a : Path m u) (b : Path m w) :
    Label (pointedSubgroup p v) :=
  let P := FundamentalGroupoid.map p
  let k := P.map (FundamentalGroupoid.fromPath ⟦ν⟧)
  let D := FundamentalGroupoid.map (p.comp L)
  label _ (.of (k ≫ D.map (FundamentalGroupoid.fromPath ⟦a⟧) ≫
    eqToHom (congrArg FundamentalGroupoid.mk e) ≫
    inv (D.map (FundamentalGroupoid.fromPath ⟦b⟧)) ≫ inv k))

theorem label_from_source [PathConnectedSpace E] (L : C(M,E)) (m : M) (ν : Path v (L m))
    {u w : M} (e : p (L u) = p (L w)) (a : Path m u) (b : Path m w) :
    fiberPairLabel p v (L u) (L w) e = sheetLabel p v L m ν e a b := by
  let α := FundamentalGroupoid.fromPath ⟦ν⟧
  let A := (FundamentalGroupoid.map L).map (FundamentalGroupoid.fromPath ⟦a⟧)
  let B := (FundamentalGroupoid.map L).map (FundamentalGroupoid.fromPath ⟦b⟧)
  let P := FundamentalGroupoid.map p
  refine (loopLabel_independent P _ (α ≫ A) _ (α ≫ B)
    (congrArg FundamentalGroupoid.mk e)).trans ?_
  apply congrArg (label _)
  apply End.ext
  simp only [loopFromPaths,Functor.map_comp,IsIso.inv_comp,Category.assoc]
  rfl

end SurfaceConcordance.Qiao
