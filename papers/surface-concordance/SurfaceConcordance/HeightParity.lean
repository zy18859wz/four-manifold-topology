import SurfaceConcordance.HeightCircuit

/-! Section 3: parity at a nonidentity self-dual component. Here δ is
literally the difference of the added heights of the two preimages. Its
only local hypothesis at a zero is injectivity in a neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Filter Topology Set FamilyParity CircleCount HeightCrossings
open scoped Classical
variable {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (A : C(M,X × I)) (h : C(M,ℝ)) (K : ConnectedComponents (UnorderedDouble A))
    (circle : Nonempty (componentSet K ≃ₜ Round))
    (simple : ∀ q ∈ orderedOver K, delta A h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A h) U)

/-- A closed subset of the *unordered* double locus. -/
theorem closed_unordered_zeroes : IsClosed (forgetOrder '' zeroes A h) := by
  rw [← FamilyLocus.quotient_forgetOrder.isCoinducing.isClosed_preimage,saturated]
  exact closed_zeroes A h

include simple in
theorem discrete_component_zeroes : IsDiscrete (componentSet K ∩ forgetOrder '' zeroes A h) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro z ⟨hz,q,hq,rfl⟩
  obtain ⟨U,nh,inj⟩ := simple q hz hq
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp nh
  refine ⟨forgetOrder '' V,OrderedDouble.isCoveringMap_forgetOrder.isOpenMap _ op,?_⟩
  ext y
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,_,hy⟩
    have zero : r ∈ zeroes A h := by
      rw [← saturated]
      exact hy
    have eq := inj (sub hr) (sub mem) ((show delta A h r = 0 from zero).trans
      (show delta A h q = 0 from hq).symm)
    exact congrArg forgetOrder eq
  · rintro rfl
    exact ⟨⟨q,mem,rfl⟩,hz,q,hq,rfl⟩

include circle simple in
theorem finite_component_zeroes : (componentSet K ∩ forgetOrder '' zeroes A h).Finite := by
  have c : IsCompact (componentSet K) := isCompact_iff_compactSpace.mpr circle.some.symm.compactSpace
  exact (c.inter_right (closed_unordered_zeroes A h)).finite (discrete_component_zeroes A h K simple)

include circle simple in
theorem traversal_away : ∃ l : C(I,OrderedDouble A), Traversal K l ∧ delta A h (l 0) ≠ 0 := by
  have inf : Infinite (componentSet K) := Infinite.of_injective _ circle.some.symm.injective
  have fin := finite_component_zeroes A h K circle simple
  obtain ⟨u,hu⟩ := (fin.preimage (f:=fun u : componentSet K => u.val) Subtype.val_injective.injOn).exists_notMem
  obtain ⟨l,hl,e⟩ := exists_traversal K circle.some u
  exact ⟨l,hl,fun eq => hu ⟨u.property,l 0,eq,e⟩⟩

def along (l : C(I,OrderedDouble A)) : C(I,ℝ) :=
  ⟨delta A h ∘ l,(continuous_delta A h).comp l.continuous⟩

theorem along_endpoints (l : C(I,OrderedDouble A)) (hl : Traversal K l) (ne : delta A h (l 0) ≠ 0) :
    along A h l 1 ≠ 0 ∧
    (((positive (along A h l 1) - positive (along A h l 0) : ℤ) : ZMod 2) =
      if IsConnected (orderedOver K) then 1 else 0) := by
  change delta A h (l 1) ≠ 0 ∧
    (((positive (delta A h (l 1)) - positive (delta A h (l 0)) : ℤ) : ZMod 2) = _)
  by_cases eq : l 1 = l 0
  · rw [ite_eq_right (fun hc => hl.monodromy.mp hc eq),eq,sub_self,Int.cast_zero]
    exact ⟨ne,rfl⟩
  · have sw := ((forgetOrder_eq_iff _ _).mp hl.same.symm).resolve_left (Ne.symm eq)
    rw [ite_eq_left (hl.monodromy.mpr eq),← sw,delta_swap]
    refine ⟨neg_ne_zero.mpr ne,?_⟩
    rcases ne.lt_or_gt with ht|ht
    · rw [positive,positive,ite_eq_left (neg_pos.mpr ht),ite_eq_right (not_lt.mpr ht.le)]
      decide
    · rw [positive,positive,ite_eq_right (not_lt.mpr (neg_nonpos.mpr ht.le)),ite_eq_left ht]
      decide

def circuit_zero (l : C(I,OrderedDouble A)) (hl : Traversal K l) (t : Roots (along A h l)) :
    ↥(componentSet K ∩ forgetOrder '' zeroes A h) :=
  ⟨forgetOrder (l t.val),hl.over _,l t.val,t.property,rfl⟩

theorem root_lt_one (l : C(I,OrderedDouble A)) (hl : Traversal K l) (ne : delta A h (l 0) ≠ 0)
    (t : Roots (along A h l)) : t.val < 1 :=
  lt_of_le_of_ne le_top fun e => (along_endpoints A h K l hl ne).1 (e ▸ t.property)

theorem circuit_zero_bijective (l : C(I,OrderedDouble A)) (hl : Traversal K l)
    (ne : delta A h (l 0) ≠ 0) : Function.Bijective (circuit_zero A h K l hl) := by
  constructor
  · intro t u e
    exact Subtype.ext (hl.inj (root_lt_one A h K l hl ne t) (root_lt_one A h K l hl ne u)
      (congrArg Subtype.val e))
  · rintro ⟨z,hk,hz⟩
    obtain ⟨t,_,e⟩ := hl.onto z hk
    have zt : l t ∈ zeroes A h := by
      rw [← saturated]
      change forgetOrder (l t) ∈ forgetOrder '' zeroes A h
      rwa [e]
    exact ⟨⟨t,zt⟩,Subtype.ext e⟩

include simple in
theorem along_simple (l : C(I,OrderedDouble A)) (hl : Traversal K l)
    (ne : delta A h (l 0) ≠ 0) (t : Roots (along A h l)) :
    ∃ U ∈ 𝓝 t.val, InjOn (along A h l) U := by
  obtain ⟨V,op,inj⟩ := simple _ (hl.over t.val) t.property
  refine ⟨l ⁻¹' V ∩ Iio 1,inter_mem (l.continuous.continuousAt.preimage_mem_nhds op)
    (Iio_mem_nhds (root_lt_one A h K l hl ne t)),?_⟩
  intro x hx y hy e
  exact hl.inj hx.2 hy.2 (congrArg forgetOrder (inj hx.1 hy.1 e))

include circle simple in
theorem component_parity :
    (Nat.card ↥(componentSet K ∩ forgetOrder '' zeroes A h) : ZMod 2) =
      if IsConnected (orderedOver K) then 1 else 0 := by
  obtain ⟨l,hl,ne⟩ := traversal_away A h K circle simple
  have fin := finite_component_zeroes A h K circle simple
  let equiv := Equiv.ofBijective _ (circuit_zero_bijective A h K l hl ne)
  letI : Finite ↥(componentSet K ∩ forgetOrder '' zeroes A h) := fin.to_subtype
  letI : Finite (Roots (along A h l)) := Finite.of_injective _ equiv.injective
  obtain ⟨h₁,bit⟩ := along_endpoints A h K l hl ne
  rw [← Nat.card_congr equiv]
  exact (mod_two_count _ ne h₁ (along_simple A h K simple l hl ne)).trans bit

end SurfaceConcordance.Raised
