import SurfaceConcordance.HeightCrossings
import SurfaceConcordance.RaisedLocus

/-! A once-around lift on an actual component of the unordered double locus,
starting over any specified point. Only the endpoint is allowed to repeat
in projection. The monodromy is the connectedness test for this component. -/
noncomputable section
namespace SurfaceConcordance.HeightCrossings
open Filter Topology Set FamilyParity CircleCount
open scoped Classical

theorem circuit_apply (t : I) : circuit t = ((t : ℝ) : Round) := by
  change (((1:ℤ) • ((t : ℝ) * 1) + 0 : ℝ) : Round) = _
  simp

theorem circuit_injective : InjOn circuit (Iio 1) := by
  intro t ht u hu eq
  rw [circuit_apply,circuit_apply] at eq
  have h (z : I) (l : z < 1) : (z : ℝ) ∈ Ico (0:ℝ) (0+1) :=
    ⟨z.property.1,by rw [zero_add]; exact l⟩
  exact Subtype.ext (AddCircle.injOn_coe_Ico (1:ℝ) 0 (h t ht) (h u hu) eq)

theorem circuit_onto (x : Round) : ∃ t : I, t < 1 ∧ circuit t = x := by
  obtain ⟨r,h,e⟩ := AddCircle.eq_coe_Ico x
  exact ⟨⟨r,h.1,h.2.le⟩,h.2,(circuit_apply _).trans e⟩

variable {M Y : Type*} {A : M → Y}

def orderingSheets (u : UnorderedDouble A) : (forgetOrder ⁻¹' {u}) ≃ Fin 2 := by
  let a := (Quotient.exists_rep u).choose
  have ha : forgetOrder a = u := (Quotient.exists_rep u).choose_spec
  have hb : forgetOrder a.swap = u := ((forgetOrder_eq_iff _ _).mpr (Or.inr rfl)).trans ha
  let z : Fin 2 → (forgetOrder ⁻¹' {u}) := ![⟨a,ha⟩,⟨a.swap,hb⟩]
  have ne : z 1 ≠ z 0 := fun e => a.swap_ne (congrArg Subtype.val e)
  refine (Equiv.ofBijective z ⟨?_,?_⟩).symm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (ne h.symm).elim
    · exact fun h => (ne h).elim
    · exact fun _ => rfl
  · intro w
    rcases (forgetOrder_eq_iff a w.val).mp (ha.trans w.property.symm) with h|h
    · exact ⟨0,Subtype.ext h⟩
    · exact ⟨1,Subtype.ext h⟩

variable [TopologicalSpace M] (K : ConnectedComponents (UnorderedDouble A))

structure Traversal (l : C(I,OrderedDouble A)) : Prop where
  over : ∀ t, forgetOrder (l t) ∈ componentSet K
  same : forgetOrder (l 1) = forgetOrder (l 0)
  inj : InjOn (forgetOrder ∘ l) (Iio 1)
  onto : ∀ z ∈ componentSet K, ∃ t : I, t < 1 ∧ forgetOrder (l t) = z
  monodromy : IsConnected (orderedOver K) ↔ l 1 ≠ l 0

theorem exists_traversal [T2Space M] (e : componentSet K ≃ₜ Round) (w : componentSet K) :
    ∃ l : C(I,OrderedDouble A), Traversal K l ∧ forgetOrder (l 0) = w.val := by
  let c : C(Round,UnorderedDouble A) :=
    ⟨fun t => (e.symm (t + e w)).val,
      continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.add continuous_const))⟩
  have inj : Function.Injective c := fun _ _ h => add_right_cancel (e.symm.injective (Subtype.ext h))
  have ran : range c = componentSet K := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact (e.symm (t + e w)).property
    · intro hz
      refine ⟨e ⟨z,hz⟩ - e w,?_⟩
      change (e.symm (e ⟨z,hz⟩ - e w + e w)).val = z
      rw [sub_add_cancel,e.symm_apply_apply]
  let x : Round := ((0:ℝ) : Round)
  let γ := circuit.map c.continuous
  let a := (orderingSheets (c x)).symm 0
  let hp := OrderedDouble.isCoveringMap_forgetOrder (A:=A)
  let l := hp.liftPath γ a.val (γ.source.trans a.property.symm)
  have pr (t : I) : forgetOrder (l t) = c (circuit t) := congrFun (hp.liftPath_lifts _ _ _) t
  have init : l 0 = a.val := hp.liftPath_zero _ _ _
  have btm : forgetOrder (l 0) = c x := (pr _).trans (congrArg c circuit.source)
  refine ⟨l,⟨fun t => ran ▸ ⟨circuit t,(pr t).symm⟩,
    (pr _).trans ((congrArg c circuit.target).trans btm.symm),?_,?_,?_⟩,?_⟩
  · intro t ht u hu eq
    exact circuit_injective ht hu (inj ((pr t).symm.trans (eq.trans (pr u))))
  · intro z hz
    obtain ⟨y,rfl⟩ := (show z ∈ range c by rwa [ran])
    obtain ⟨t,ht,rfl⟩ := circuit_onto y
    exact ⟨t,ht,pr t⟩
  · have key := circuit_bit hp orderingSheets c inj
    rw [ran] at key
    have ret : hp.monodromy (Path.Homotopic.Quotient.mk γ) a = a ↔ l 1 = l 0 := by
      rw [init]
      exact Subtype.ext_iff
    change (if hp.monodromy (Path.Homotopic.Quotient.mk γ) a = a then (0:ZMod 2) else 1) =
      (if IsConnected (orderedOver K) then 1 else 0) at key
    constructor
    · intro h eq
      rw [ite_eq_left (ret.mpr eq),ite_eq_left h] at key
      exact zero_ne_one key
    · intro ne
      by_contra h
      rw [ite_eq_right (mt ret.mp ne),ite_eq_right h] at key
      exact one_ne_zero key
  · refine btm.trans ?_
    change (e.symm (x + e w)).val = _
    simp [x]
end SurfaceConcordance.HeightCrossings
