import PhysicalRimAxis
import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! A concrete nonmembership test for the nested longitude word in the
last segment. The test uses only signed torus-edge coordinates and the
positions of the two old slopes, and tolerates distinct old basepoints. -/
noncomputable section
namespace EmbeddedSurfaces.PhysicalRimAxis
open Function Amalgam Alexander
universe u
local notation "Z" => Multiplicative ℤ

theorem longitude_out {K : Type u} [Group K] (a : Marking K) (x : K)
    (z : a.character x=1) (inf : orderOf x=0) : (x,(1:Z)) ∉ (RimSurgery.knotEdge a.meridian).range := by
  rintro ⟨⟨m,b⟩,he⟩
  have e : a.meridian ^ m.toAdd=x := congrArg Prod.fst he
  have pos := congrArg a.character e
  rw [map_zpow,a.positive,z,←show MonoidHom.id Z m = (Multiplicative.ofAdd (1:ℤ))^m.toAdd from
      MonoidHom.apply_mint _ (MonoidHom.id Z) m] at pos
  change m=1 at pos
  rw [pos] at e
  change a.meridian ^ (0:ℤ)=x at e
  rw [zpow_zero] at e
  rw [← e,orderOf_one] at inf
  contradiction

private theorem side_out {A B : Type u} [Group A] [Group B] {E : Type*} [Group E]
    (l : E →* A) (j : E →* B) (hl : Injective l) (hj : Injective j) {x : B}
    (hx : x∉j.range) : right l j x∉(left l j).range := by
  intro mem
  have sides (b : Bool) : Injective (edge l j b) := by cases b; exact hl; exact hj
  have h := Monoid.PushoutI.inf_of_range_eq_base_range (φ:=edge l j) sides (show false≠true by decide)
  have base : right l j x ∈ (Monoid.PushoutI.base (edge l j)).range := h ▸
    (show right l j x ∈ (left l j).range ⊓ (right l j).range from ⟨mem,x,rfl⟩)
  obtain ⟨z,hz⟩ := base
  exact hx ⟨z,(Monoid.PushoutI.of_injective (φ:=edge l j) sides true) ((Monoid.PushoutI.of_apply_eq_base _ true z).trans hz)⟩

variable {G H K K' : Type u} [Group G] [Group H] [Group K] [Group K']
    (m : Z × Z →* G) (a : Marking K) (l : K) (V : H ≃* GroupPushout m (RimSurgery.knotEdge a.meridian))
    (m' : Z × Z →* H) (b : Marking K') (l' : K')
local notation "j" => RimSurgery.knotEdge a.meridian
local notation "j'" => RimSurgery.knotEdge b.meridian
local notation "Y" => (V.symm (right m j (l,1)))⁻¹

/-- Translation length two and root-freeness for the signed product of the
two genuine knot-vertex longitudes on the outer amalgam tree. -/
theorem nested (hm : Injective m) (hm' : Injective m')
    (χ : GroupPushout m j →* Z) (det : ∀ z, χ (V (m' z))=z.1)
    (slope : ∀ z : Z, V (m' (1,z)) ∈ (left m j).range)
    (leaf₁ : χ (right m j (l,1))=1)
    (zero₁ : a.character l=1) (inf₁ : orderOf l=0)
    (zero₂ : b.character l'=1) (inf₂ : orderOf l'=0) :
    let T := Segment.tree m' j' hm' (Rim.proj_split b).injective
    let w := right m' j' (l',1) * (left m' j' (V.symm (right m j (l,1))))⁻¹
    T.translationLength w=2 ∧ T.IsHyperbolic w ∧ FreeBoundary.RootFree w := by
  have out : Y∉m'.range := by
    rintro ⟨⟨p,q⟩,eqn⟩
    have first : p=1 := (det (p,q)).symm.trans (by rw [eqn,map_inv,MulEquiv.apply_symm_apply,map_inv,leaf₁,inv_one])
    subst p
    have hin := slope q
    rw [eqn,map_inv,MulEquiv.apply_symm_apply,Subgroup.inv_mem_iff] at hin
    exact side_out m j hm (Rim.proj_split a).injective (longitude_out a l zero₁ inf₁) hin
  have result := alternating m' j' hm' (Rim.proj_split b).injective (l',1) Y (longitude_out b l' zero₂ inf₂) out
  simpa only [map_inv] using result

end EmbeddedSurfaces.PhysicalRimAxis
#print axioms EmbeddedSurfaces.PhysicalRimAxis.nested
#print axioms EmbeddedSurfaces.PhysicalRimAxis.longitude_out
