import SurfaceConcordance.SumHomology

/-! Universal covers, their deck actions and an explicit partition of the
preimage of an open piece by the ambient left cosets of its stabilizer. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology
open SurfaceConcordance.Sum
universe u
namespace Sum
variable {X : Type u} [TopologicalSpace X] {x : X}

/-- The normalized deck action of the fundamental group. With Lean's
multiplication of loops the deck translation at the marked point uses
the reversed loop. -/
structure Deck (C : SubgroupCover x ⊥) where
  move : FundamentalGroup X x →* (C.Total ≃ₜ C.Total)
  over : ∀ g y, C.projection (move g y) = C.projection y
  start : ∀ g, move g C.point =
    (C.covering.monodromy (g⁻¹).toPath ⟨C.point,C.over⟩).val
  transitive : ∀ y z, C.projection y = C.projection z → ∃! g, move g y = z

def Deck.map {C : SubgroupCover x ⊥} (d : Deck C) (g : FundamentalGroup X x) :
    C(C.Total,C.Total) := ⟨d.move g,(d.move g).continuous⟩

theorem Deck.map_mul {C : SubgroupCover x ⊥} (d : Deck C) (a g : FundamentalGroup X x) :
    d.map (a * g) = (d.map a).comp (d.map g) := by
  ext y
  change d.move (a * g) y = d.move a (d.move g y)
  rw [_root_.map_mul,Homeomorph.mul_apply]

theorem onto [PathConnectedSpace X] (C : SubgroupCover x ⊥) :
    Function.Surjective C.projection := by
  intro y
  let a := C.covering.monodromy ⟦PathConnectedSpace.somePath x y⟧ ⟨C.point,C.over⟩
  exact ⟨a.val,a.property⟩

end Sum

/-- Classification of universal covers, deck transformations and the action
on a fibre. The input cover is connected and has trivial image subgroup. -/
axiom External.universal_deck {X : Type u} [TopologicalSpace X] {x : X}
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (C : SubgroupCover x ⊥) :
    Nonempty (Deck C)

/-- The natural equivariant lift of a π₁-injective open inclusion. -/
axiom External.open_cover_lift {W : Type u} [TopologicalSpace W] {w : W}
    [PathConnectedSpace W] [LocallyPathConnectedSpace W] (A : Piece W w)
    (inj : Function.Injective A.hom) {C : SubgroupCover w ⊥} (d : Deck C)
    {T : SubgroupCover A.v ⊥} (t : Deck T) :
    ∃ j : C(T.Total,C.Total), IsOpenEmbedding j ∧
      (∀ y, C.projection (j y) = (T.projection y).val) ∧
      j T.point = (C.covering.monodromy ⟦A.access⟧ ⟨C.point,C.over⟩).val ∧
      ∀ g, j.comp (t.map g) = (d.map (A.hom g)).comp j

/-- Integral Hurewicz on the simply connected cover, composed with the
inverse of the covering isomorphism on π₂. -/
axiom External.universal_hurewicz {X : Type u} [TopologicalSpace X] {x : X}
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] {C : SubgroupCover x ⊥}
    (d : Deck C) : ∃ L : PiTwo X x ≃ₗ[ℤ] H₂ C.Total, ∀ g b,
      L (piTwoRep X x g b) = hm (d.map g) (L b)

namespace Sum
variable {W : Type u} [TopologicalSpace W] {w : W}
  {C : SubgroupCover w ⊥} (d : Deck C) (A : Piece W w)
  {T : SubgroupCover A.v ⊥} (t : Deck T) (j : C(T.Total,C.Total))
  (op : IsOpenEmbedding j) (over : ∀ y, C.projection (j y) = (T.projection y).val)
  (eqv : ∀ g, j.comp (t.map g) = (d.map (A.hom g)).comp j)

def translated (c : FundamentalGroup W w ⧸ A.K) := (d.map c.out).comp j

include over eqv in
theorem translate_disjoint : Pairwise fun c e =>
    Disjoint (range (translated d A j c)) (range (translated d A j e)) := by
  intro c e ne
  apply disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ ⟨z,h⟩
  change d.move e.out (j z) = d.move c.out (j y) at h
  have pr : T.projection y = T.projection z := by
    apply Subtype.ext
    rw [← over,← over,← d.over c.out (j y),← d.over e.out (j z),h]
  obtain ⟨a,ha,_⟩ := t.transitive y z pr
  have same : d.move (e.out * A.hom a) (j y) = d.move c.out (j y) := by
    rw [map_mul,Homeomorph.mul_apply]
    have E : j (t.move a y) = d.move (A.hom a) (j y) := DFunLike.congr_fun (eqv a) y
    rw [← E,ha,h]
  have unique := (d.transitive (j y) (d.move c.out (j y)) (d.over _ _).symm).unique same rfl
  apply ne
  have hc : (QuotientGroup.mk e.out : FundamentalGroup W w ⧸ A.K) = QuotientGroup.mk c.out := by
    apply QuotientGroup.eq.mpr
    exact ⟨a,by rw [← unique,inv_mul_cancel_left]⟩
  rw [QuotientGroup.out_eq',QuotientGroup.out_eq'] at hc
  exact hc.symm

include over eqv in
theorem translate_range :
    (⋃ c, range (translated d A j c)) = C.projection ⁻¹' A.U := by
  ext y
  constructor
  · intro hy
    obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hy
    change C.projection (d.move c.out (j z)) ∈ A.U
    rw [d.over,over]
    exact (T.projection z).property
  · intro hy
    obtain ⟨z,hz⟩ := onto T ⟨C.projection y,hy⟩
    obtain ⟨g,hg,_⟩ := d.transitive (j z) y (by rw [over,hz])
    let c := (QuotientGroup.mk g : FundamentalGroup W w ⧸ A.K)
    obtain ⟨a,ha⟩ := (show c.out⁻¹ * g ∈ A.hom.range from
      QuotientGroup.eq.mp (QuotientGroup.out_eq' c))
    refine mem_iUnion.mpr ⟨c,t.move a z,?_⟩
    change d.move c.out (j (t.move a z)) = y
    have E : j (t.move a z) = d.move (A.hom a) (j z) := DFunLike.congr_fun (eqv a) z
    rw [E,← Homeomorph.mul_apply,← map_mul,ha,mul_inv_cancel_left,hg]

include op over eqv in
theorem sheet_partition : Partition (C.projection ⁻¹' A.U) (translated d A j) :=
  ⟨fun c => (d.move c.out).isOpenEmbedding.comp op,
   translate_disjoint d A t j over eqv,translate_range d A t j over eqv⟩

end Sum
end SurfaceConcordance
