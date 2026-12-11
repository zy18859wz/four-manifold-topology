import SurfaceConcordance.SumFactors
import SurfaceConcordance.SumSheets
import SurfaceConcordance.SumMV

/-! The inclusion attached to a translate of a punctured summand. We prove
both covariance and the balancing identity from the action on the lifts. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Topology Set
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    [LocallyPathConnectedSpace W] [PathConnectedSpace W] [T2Space X]
    {w : W} {x : X} {C : SubgroupCover w ⊥} (d : Deck C)
    {A : Piece W w} {n : ℕ} (F : Fill A X x n) (inj : Function.Injective A.hom)
    (T : SubgroupCover A.v ⊥)

def Piece.cover (A : Piece W w) : SubgroupCover A.v ⊥ :=
  (External.hatcher_subgroup_cover A.semi A.v ⊥).some

theorem Fill.lifted_inclusions :
    ∃ (j : FundamentalGroup W w → C(T.Total,C.Total)) (L : PiTwo X x ≃ₗ[ℤ] H₂ T.Total),
      Partition (A.lifted C) (fun c : FundamentalGroup W w ⧸ A.K => j c.out) ∧
      (∀ g (k : A.K) v, hm (j (g * k)) (L v) =
        hm (j g) (L (piTwoRep X x (F.isoGroup inj k) v))) ∧
      (∀ g a v, hm (d.map a) (hm (j g) v) = hm (j (a*g)) v) := by
  obtain ⟨t⟩ := External.universal_deck T
  obtain ⟨j,op,over,_,eqv⟩ := External.open_cover_lift A inj d t
  obtain ⟨E,act⟩ := F.equivariant inj
  obtain ⟨H,nat⟩ := External.universal_hurewicz t
  refine ⟨fun g => (d.map g).comp j,E.trans H,sheet_partition d A t j op over eqv,?_,?_⟩
  · intro g k v
    let b := (MonoidHom.ofInjective inj).symm k
    have e : A.hom b = k.val :=
      congrArg Subtype.val ((MonoidHom.ofInjective inj).apply_symm_apply k)
    have commute : j.comp (t.map b) = (d.map k.val).comp j := by rw [← e,eqv]
    simp only [LinearEquiv.trans_apply,act,nat,Deck.map_mul]
    change hm ((d.map g).comp ((d.map k.val).comp j)) (H (E v)) = _
    rw [← commute]
    exact hm_comp_apply (t.map b) ((d.map g).comp j) _
  · intro g a v
    simp only [Deck.map_mul]
    exact (hm_comp_apply ((d.map g).comp j) (d.map a) v).symm

include F inj d in
theorem Fill.lifted_zero (asph : HasContractibleCover X) : Subsingleton (H₂ (A.lifted C)) := by
  obtain ⟨_,L,par,_,_⟩ := F.lifted_inclusions d inj A.cover
  letI := External.cover_piTwo_zero x asph
  exact par.zero (fun _ => L.surjective.subsingleton)

end SurfaceConcordance.Sum
