import SurfaceConcordance.EightHQ

/-! The forgetful map on the self-intersection bordism invariant.
No choice of normal data enters the characteristic numbers. -/
noncomputable section
namespace SurfaceConcordance.HQ
open Set Topology SpatialCount FamilyLocus FamilyParity
open scoped Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {M X E R B : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace E]
    [PathConnectedSpace E] [LocallyPathConnectedSpace X]
    [TopologicalSpace R] [TopologicalSpace B]
    (A : C(M,X × I)) (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (L : C(M,E)) (hL : ∀ x,p (L x) = (A x).1)
    (v : E) (D : Coordinate (pointedSubgroup p v))
    (q : R → B) (k : C(R,Paths A))

def part : Set B := {x | ∃ z,q z = x ∧ tag A p hp L hL v (k z) = D.val}

def Equivariant : Prop := ∀ z w,q z = q w → z ≠ w → k z = exchange A (k w)

theorem clopen_part (hq : IsCoveringMap q) (s : ∀ x,(q ⁻¹' {x}) ≃ Fin 2)
    (equiv : Equivariant A q k) : IsClopen (part A p hp L hL v D q k) := by
  have sur : Function.Surjective q := fun x => ⟨((s x).symm 0).val,((s x).symm 0).property⟩
  have e : q ⁻¹' part A p hp L hL v D q k = {z | tag A p hp L hL v (k z) = D.val} := by
    ext z
    constructor
    · rintro ⟨w,h,hw⟩
      by_cases hz : z = w
      · exact hz.symm ▸ hw
      · change tag A p hp L hL v (k z) = D.val
        rw [equiv z w h.symm hz,tag_exchange,hw,D.property.1]
    · exact fun h => ⟨z,rfl,h⟩
  rw [← (hq.isOpenMap.isQuotientMap hq.continuous sur).isClopen_preimage,e]
  exact ((tag_local A p hp L hL v).comp_continuous k.continuous).isClopen_fiber _

theorem actual_part :
    part A p hp L hL v D forgetOrder (cycleMap A) = locus (mapLabel p v A L hL) D := by
  ext u
  simp only [part,mem_setOf_eq,tag_cycle,locus]

theorem actual_equivariant : Equivariant A forgetOrder (cycleMap A) := by
  intro z w e ne
  rcases (forgetOrder_eq_iff _ _).mp e with h | h
  · exact (ne h).elim
  · subst w; rfl

variable {q} (hq : IsCoveringMap q) (s : ∀ x,(q ⁻¹' {x}) ≃ Fin 2)
def weighted (U : Set B) {x y : B} (a : Path x y) : ZMod 2 :=
  if x ∈ U then transportBit hq s a else 0

theorem closed_weight (U : Set B) (cl : IsClopen U) (σ : C(I × I,B)) :
    weighted hq s U (leg₀.map σ.continuous) + weighted hq s U (leg₁.map σ.continuous) +
    weighted hq s U (hypotenuse.map σ.continuous) = 0 := by
  have e : σ (1,0) ∈ U ↔ σ (0,0) ∈ U := by
    change (1,0) ∈ σ ⁻¹' U ↔ (0,0) ∈ σ ⁻¹' U
    rcases isClopen_iff.mp (cl.preimage σ.continuous) with h|h <;> simp [h]
  unfold weighted
  rw [if_congr e rfl rfl]
  split
  · exact triangle_sum hq s σ
  · simp

include hq s in
/-- Evaluate on every boundary component of an arbitrary compact
bordism with double cover and equivariant path decoration. -/
theorem bordism_zero [T2Space B] [CompactSpace B] (equiv : Equivariant A q k)
    (bdry : Set B) (man : SurfaceBoundary B bdry)
    (ι : Type*) [Fintype ι] (c : ι → C(Round,B))
    (inj : Function.Injective (fun z : ι × Round => c z.1 z.2))
    (exh : ∀ b, b ∈ bdry ↔ ∃ i x, c i x = b) :
    (∑ i, if c i ((0:ℝ) : Round) ∈ part A p hp L hL v D q k then
       (if IsConnected (q ⁻¹' range (c i)) then (1 : ZMod 2) else 0) else 0) = 0 := by
  obtain ⟨n,σ,rel⟩ := surfaceFundamentalClass B bdry man ι c inj exh
  let U := part A p hp L hL v D q k
  have cl := clopen_part A p hp L hL v D q k hq s equiv
  have h := rel (fun {_ _} a => weighted hq s U a)
  simp only [closed_weight hq s U cl,Finset.sum_const_zero] at h
  have hi (i : ι) : Function.Injective (c i) :=
    fun x y e => congrArg Prod.snd (inj (a₁ := (i,x)) (a₂ := (i,y)) e)
  simpa only [weighted,fun i => circuit_bit hq s (c i) (hi i)] using h

end SurfaceConcordance.HQ
