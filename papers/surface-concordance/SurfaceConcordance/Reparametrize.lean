import SurfaceConcordance.CircleCount
import SurfaceConcordance.Tracks
import SurfaceConcordance.CoverLabels

/-! Transport of actual double pairs and their component counts, including simultaneous
reversal of source and target time for a track that need not preserve time. -/

noncomputable section
namespace SurfaceConcordance
open Topology CircleCount
namespace Reparametrize
variable {M N Q R G : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : M → Q} {B : N → R} (e : M ≃ₜ N)
  (h : ∀ x y, A x = A y ↔ B (e x) = B (e y))

def ordered : OrderedDouble A ≃ₜ OrderedDouble B :=
  (e.prodCongr e).subtype (fun x => and_congr e.injective.ne_iff.symm (h x.1 x.2))

def unordered : UnorderedDouble A ≃ₜ UnorderedDouble B := by
  let t := ordered e h
  let f : UnorderedDouble A ≃ UnorderedDouble B := Quotient.congr t.toEquiv (by
    intro p q
    change (p = q ∨ p.swap = q) ↔ (t p = t q ∨ t (p.swap) = t q)
    simp)
  refine ⟨f, ?_, ?_⟩
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp t.continuous
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp t.symm.continuous

def components : ConnectedComponents (UnorderedDouble A) ≃ ConnectedComponents (UnorderedDouble B) where
  toFun := (unordered e h).continuous.connectedComponentsMap
  invFun := (unordered e h).symm.continuous.connectedComponentsMap
  left_inv k := by
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
    simp
  right_inv k := by
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
    simp

theorem mem_componentSet_iff (u : UnorderedDouble A) (k : ConnectedComponents (UnorderedDouble A)) :
    u ∈ componentSet k ↔ unordered e h u ∈ componentSet (components e h k) :=
  (components e h).injective.eq_iff.symm

theorem mem_orderedOver_iff (z : OrderedDouble A) (k : ConnectedComponents (UnorderedDouble A)) :
    z ∈ orderedOver k ↔ ordered e h z ∈ orderedOver (components e h k) :=
  mem_componentSet_iff e h (forgetOrder z) k

variable [Group G] {H : Subgroup G} (d : OrderedDouble A → Label H) (d' : OrderedDouble B → Label H)
    (labels : ∀ z, d' (ordered e h z) = d z)

def crossed : Crossed A H d ≃ Crossed B H d' := by
  apply ((components e h).prodCongr (Equiv.refl (Coordinate H))).subtypeEquiv
  rintro ⟨k,c⟩
  let t := ordered e h
  let u := unordered e h
  let l := components e h k
  have u_comp : componentSet k ≃ₜ componentSet l := u.subtype (mem_componentSet_iff e h · k)
  have over : orderedOver k = t ⁻¹' orderedOver l := Set.ext (mem_orderedOver_iff e h · k)
  change (Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k) ∧
    ∀ z ∈ orderedOver k, d z = c.val) ↔
    (Nonempty (componentSet l ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver l) ∧
    ∀ z ∈ orderedOver l, d' z = c.val)
  apply and_congr
  · exact ⟨fun ⟨f⟩ => ⟨u_comp.symm.trans f⟩, fun ⟨f⟩ => ⟨u_comp.trans f⟩⟩
  · apply and_congr
    · rw [over, t.isConnected_preimage]
    · constructor
      · intro hl z hz
        obtain ⟨w,rfl⟩ := t.surjective z
        exact (labels w).trans (hl w ((mem_orderedOver_iff e h w k).mpr hz))
      · intro hl w hw
        exact (labels w).symm.trans (hl (t w) ((mem_orderedOver_iff e h w k).mp hw))

include e h labels in
/-- Relabeling by the pair homeomorphism preserves the parity vector. No embeddedness,
level preservation, injectivity on fundamental groups or genericity is required here. -/
theorem genericVector_eq [Finite (Crossed A H d)] [Finite (Crossed B H d')] :
    genericVector d = genericVector d' := by
  ext c
  rw [genericVector_apply, genericVector_apply]
  congr 1
  apply Nat.card_congr
  exact (crossed e h d d' labels).subtypeEquiv (fun _ => Iff.rfl)

end Reparametrize
namespace Track
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {F₀ F₁ : C(S,X)} (A : Track F₀ F₁)
open Filter
open scoped Topology
def flipTime (Y : Type*) [TopologicalSpace Y] : Y × I ≃ₜ Y × I :=
  (Homeomorph.refl Y).prodCongr unitInterval.symmHomeomorph

def flipMap (Y : Type*) [TopologicalSpace Y] : C(Y × I, Y × I) :=
  ⟨flipTime Y, (flipTime Y).continuous⟩

@[simp] theorem flipTime_twice {Y : Type*} [TopologicalSpace Y] (z : Y × I) :
    flipTime Y (flipTime Y z) = z := Prod.ext rfl (unitInterval.symm_symm _)

/-- Reverse both time coordinates. This also reverses non-level-preserving tracks. -/
def reversed : Track F₁ F₀ where
  map := (flipMap X).comp (A.map.comp (flipMap S))
  bottom := by
    have h : Tendsto unitInterval.symm (𝓝 (0 : I)) (𝓝 1) := by
      simpa using (unitInterval.continuous_symm.continuousAt (x := (0 : I))).tendsto
    filter_upwards [h.eventually A.top] with t ht
    intro z
    change flipTime X (A.map (z,unitInterval.symm t)) = _
    rw [ht]
    exact Prod.ext rfl (unitInterval.symm_symm t)
  top := by
    have h : Tendsto unitInterval.symm (𝓝 (1 : I)) (𝓝 0) := by
      simpa using (unitInterval.continuous_symm.continuousAt (x := (1 : I))).tendsto
    filter_upwards [h.eventually A.bottom] with t ht
    intro z
    change flipTime X (A.map (z,unitInterval.symm t)) = _
    rw [ht]
    exact Prod.ext rfl (unitInterval.symm_symm t)
  interior := by
    intro z t h₀ h₁
    obtain ⟨ha,hb⟩ := A.interior z (unitInterval.symm t)
      (by simpa only [unitInterval.symm_one] using unitInterval.strictAnti_symm h₁)
      (by simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm h₀)
    change 0 < unitInterval.symm (A.map (z, unitInterval.symm t)).2 ∧
      unitInterval.symm (A.map (z, unitInterval.symm t)).2 < 1
    exact ⟨by simpa only [unitInterval.symm_one] using unitInterval.strictAnti_symm hb,
      by simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm ha⟩

theorem reversed_flipTime (z : S × I) :
    A.reversed.map (flipTime S z) = flipTime X (A.map z) := by
  change flipTime X (A.map (flipTime S (flipTime S z))) = _
  rw [flipTime_twice]

theorem reverseCoincidences (x y : S × I) : A.map x = A.map y ↔
    A.reversed.map (flipTime S x) = A.reversed.map (flipTime S y) := by
  rw [reversed_flipTime, reversed_flipTime, (flipTime X).injective.eq_iff]

variable [TopologicalSpace E] [PathConnectedSpace E] (p : C(E,X)) (b : E)
    (L : C(S × I,E)) (hl : ∀ z, p (L z) = (A.map z).1)

/-- The track label uses the two points of the same fiber of the spatial lift. -/
def spatialLabel (z : OrderedDouble A.map) : Label (pointedSubgroup p b) :=
  fiberPairLabel p b (L z.val.1) (L z.val.2)
    ((hl _).trans ((congrArg Prod.fst z.property.2).trans (hl _).symm))

omit [PathConnectedSpace E] in
include hl in
theorem reversed_lifts (z : S × I) :
    p ((L.comp (flipMap S)) z) = (A.reversed.map z).1 :=
  hl (flipTime S z)

omit [PathConnectedSpace E] in
@[simp] theorem reversed_lift_bottom (z : S) : (L.comp (flipMap S)) (z, 0) = L (z, 1) := by
  change L (z, unitInterval.symm 0) = _
  rw [unitInterval.symm_zero]

omit [PathConnectedSpace E] in
include hl in
/-- A lift initialized at the terminal value of the original lift really is
the reversed lift. The statement permits a non-level-preserving time map. -/
theorem reversed_lift_unique [PreconnectedSpace S] (v : S) (hp : IsCoveringMap (p : E → X))
    (R : C(S × I,E)) (hr : ∀ z, p (R z) = (A.reversed.map z).1)
    (init : R (v,0) = L (v,1)) : R = L.comp (flipMap S) := by
  apply ContinuousMap.coe_injective
  exact hp.eq_of_comp_eq R.continuous (L.comp (flipMap S)).continuous
    (funext fun z => (hr z).trans (A.reversed_lifts p L hl z).symm) (v,0)
    (init.trans (reversed_lift_bottom L v).symm)

private theorem reverseLabel_agrees (z : OrderedDouble A.map) :
    A.reversed.spatialLabel p b (L.comp (flipMap S)) (A.reversed_lifts p L hl)
      (Reparametrize.ordered (flipTime S) A.reverseCoincidences z) = A.spatialLabel p b L hl z := by
  unfold spatialLabel
  change fiberPairLabel p b (L (flipTime S (flipTime S z.val.1)))
    (L (flipTime S (flipTime S z.val.2))) _ = _
  simp only [flipTime_twice]

/-- Finiteness of the original counted components implies finiteness for the reverse. -/
theorem reversed_finite
    [Finite (Crossed A.map (pointedSubgroup p b) (A.spatialLabel p b L hl))] :
    Finite (Crossed A.reversed.map (pointedSubgroup p b)
      (A.reversed.spatialLabel p b (L.comp (flipMap S)) (A.reversed_lifts p L hl))) :=
  Finite.of_equiv _ (Reparametrize.crossed (flipTime S) A.reverseCoincidences _ _
    (A.reverseLabel_agrees p b L hl))

/-- Reversal with the same pointed cover and the spatial lift traversed backwards
preserves the finite component count, including its genuine path-based labels. -/
theorem reversed_genericVector
    [Finite (Crossed A.map (pointedSubgroup p b) (A.spatialLabel p b L hl))]
    [Finite (Crossed A.reversed.map (pointedSubgroup p b)
      (A.reversed.spatialLabel p b (L.comp (flipMap S))
        (A.reversed_lifts p L hl)))] :
    genericVector (A.reversed.spatialLabel p b (L.comp (flipMap S))
      (A.reversed_lifts p L hl)) = genericVector (A.spatialLabel p b L hl) := by
  symm
  apply Reparametrize.genericVector_eq (flipTime S) A.reverseCoincidences
  exact A.reverseLabel_agrees p b L hl

end Track
end SurfaceConcordance
