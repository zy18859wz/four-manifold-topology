import SurfaceConcordance.HeightRegular
import SurfaceConcordance.RaisedSigns

/-! Integral cancellation on an inverse pair of distinct labels. The explicit
remaining differential-geometric hypothesis is existence of a positively
oriented adapted traversal. No signed-count equality is part of it. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Filter Topology Set FamilyParity CircleCount HeightCrossings Geometric
open scoped Classical Manifold ContDiff
variable {M X E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (A : C(M,X × I)) (h : C(M,ℝ)) (K : ConnectedComponents (UnorderedDouble A))

abbrev OverComponent := {u : UnorderedDouble (map A h) // (unordered A h u).val ∈ componentSet K}

def raisedRoot (l : C(I,OrderedDouble A)) (t : Roots (along A h l)) : OrderedDouble (map A h) :=
  (ordered A h).symm ⟨l t.val,t.property⟩

theorem raisedRoot_proj (l : C(I,OrderedDouble A)) (t : Roots (along A h l)) :
    project A h _ (map_eq A h) (raisedRoot A h l t) = l t.val :=
  congrArg Subtype.val ((ordered A h).apply_symm_apply ⟨l t.val,t.property⟩)

def raisedUnordered (l : C(I,OrderedDouble A)) (hl : Traversal K l)
    (t : Roots (along A h l)) : OverComponent A h K :=
  ⟨forgetOrder (raisedRoot A h l t),by
    change forgetOrder (project A h _ (map_eq A h) (raisedRoot A h l t)) ∈ componentSet K
    rw [raisedRoot_proj]; exact hl.over _⟩

def overEquiv : OverComponent A h K ≃ ↥(componentSet K ∩ forgetOrder '' zeroes A h) where
  toFun q := ⟨_,q.property,(unordered A h q.val).property⟩
  invFun z := ⟨(unordered A h).symm ⟨z.val,z.property.2⟩,by
    rw [Homeomorph.apply_symm_apply]; exact z.property.1⟩
  left_inv q := Subtype.ext ((unordered A h).symm_apply_apply q.val)
  right_inv z := by
    have eq := congrArg Subtype.val ((unordered A h).apply_symm_apply ⟨z.val,z.property.2⟩)
    exact Subtype.ext eq

theorem raisedUnordered_bijective (l : C(I,OrderedDouble A)) (hl : Traversal K l)
    (ne : delta A h (l 0) ≠ 0) : Function.Bijective (raisedUnordered A h K l hl) := by
  have eq : overEquiv A h K ∘ raisedUnordered A h K l hl = circuit_zero A h K l hl := by
    funext t
    exact Subtype.ext (congrArg forgetOrder (raisedRoot_proj A h l t))
  have b := circuit_zero_bijective A h K l hl ne
  rw [← eq] at b
  exact ⟨fun _ _ e => b.1 (congrArg (overEquiv A h K) e),fun z => by
    obtain ⟨t,ht⟩ := b.2 (overEquiv A h K z)
    exact ⟨t,(overEquiv A h K).injective ht⟩⟩

theorem return_same_label {G : Type*} [Group G] {H : Subgroup G}
    (d : OrderedDouble A → Label H) (sw : ∀ q, d q.swap = reverseLabel H (d q))
    (lc : IsLocallyConstant d)
    (mixed : ∀ q ∈ orderedOver K, reverseLabel H (d q) ≠ d q)
    (l : C(I,OrderedDouble A)) (hl : Traversal K l) : l 1 = l 0 := by
  have e : d (l 1) = d (l 0) := (lc.comp_continuous l.continuous).apply_eq_of_preconnectedSpace 1 0
  rcases (forgetOrder_eq_iff _ _).mp hl.same.symm with h|h
  · exact h.symm
  · exact (mixed _ (hl.over 0) ((sw _).symm.trans ((congrArg d h).trans e))).elim

section Oriented
variable {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (B : C(S × I,X × I)) (u : C(S × I,ℝ)) (J : ConnectedComponents (UnorderedDouble B))

/-- The matrix indexed by the sheet derivatives has a positively oriented
adapted basis for the difference derivative whose height entry is the actual
velocity of the height difference pulled back to this lifted circuit. -/
def AdaptedCircuit : Prop :=
  ∃ l : C(I,OrderedDouble B), Traversal J l ∧ delta B u (l 0) ≠ 0 ∧
    ∀ t : Roots (along B u l), ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (HeightCrossings.extend (along B u l)) d t.val ∧
      ∃ (M frame : HeightSigns.Six) (bottom : Matrix (Fin 1) (Fin 5) ℝ),
        doubleMatrix o w B u (raisedRoot B u l t) = HeightSigns.sheetMatrix M ∧
        0 < HeightSigns.frameVolume frame ∧ M * frame = HeightSigns.adapted bottom d

theorem integerSign_eq (x : ℝ) : (integerSign x : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with n|e|p
  · simp [integerSign,n,not_lt.mpr n.le,Real.sign_of_neg n]
  · simp [integerSign,e]
  · simp [integerSign,p,Real.sign_of_pos p]

theorem adapted_step (l : C(I,OrderedDouble B)) (t : Roots (along B u l))
    (d : ℝ) (nd : d ≠ 0)
    (M frame : HeightSigns.Six) (bottom : Matrix (Fin 1) (Fin 5) ℝ)
    (eq : doubleMatrix o w B u (raisedRoot B u l t) = HeightSigns.sheetMatrix M)
    (pos : 0 < HeightSigns.frameVolume frame) (mat : M * frame = HeightSigns.adapted bottom d) :
    intersectionSign o w B u (raisedRoot B u l t) = weight (decide (0 < d)) := by
  have e : intersectionSign o w B u (raisedRoot B u l t) = integerSign d := by
    apply Int.cast_injective (α:=ℝ)
    rw [intersectionSign,integerSign_eq,eq,HeightSigns.frameVolume_eq,integerSign_eq]
    exact HeightSigns.derivative_sign M frame bottom d pos mat
  rw [e]
  rcases nd.lt_or_gt with n|p
  · simp [integerSign,weight,n,not_lt.mpr n.le]
  · simp [integerSign,weight,p]

variable [TopologicalSpace E] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (B z).1)

theorem paired_cancel (J : ConnectedComponents (UnorderedDouble B)) [Fintype (OverComponent B u J)]
    (lc : IsLocallyConstant (SpatialCount.mapLabel p v B L hL))
    (mixed : ∀ q ∈ orderedOver J, reverseLabel _ (SpatialCount.mapLabel p v B L hL q) ≠
      SpatialCount.mapLabel p v B L hL q)
    (oriented : AdaptedCircuit o w B u J) :
    (∑ q : OverComponent B u J, signedPoint o w B u p v L hL q.val) = 0 := by
  obtain ⟨l,hl,ne,adapt⟩ := oriented
  let d := SpatialCount.mapLabel p v B L hL
  have close := return_same_label B J d
    (fun q => fiberPairLabel_swap p v (SpatialCount.spatialEq p B L hL q)) lc mixed l hl
  let e := Equiv.ofBijective _ (raisedUnordered_bijective B u J l hl ne)
  letI := Fintype.ofEquiv _ e.symm
  choose a na der coords using adapt
  let up (t : Roots (along B u l)) := decide (0 < a t)
  have wt (t : Roots (along B u l)) : intersectionSign o w B u (raisedRoot B u l t) = weight (up t) := by
    obtain ⟨m,f,b,eq,pos,mat⟩ := coords t
    exact adapted_step o w B u l t (a t) (na t) m f b eq pos mat
  have ends : along B u l 1 = along B u l 0 := congrArg (delta B u) close
  have z : ∑ t, weight (up t) = 0 := by
    have h₁ : along B u l 1 ≠ 0 := ends ▸ (show along B u l 0 ≠ 0 from ne)
    rw [signed_count _ ne h₁ up (fun t => step_of_derivative _ _ _ (na t) (der t)),ends,sub_self]
  let c := SignedTarget.basisClass (pointedSubgroup p v) (d (l 0),0)
  calc
    _ = ∑ t, weight (up t) • c := by
      symm
      apply Fintype.sum_equiv e
      intro t
      change _ = intersectionSign o w B u (raisedRoot B u l t) • SignedTarget.basisClass _
        (d (project B u _ (map_eq B u) (raisedRoot B u l t)),0)
      have eq : d (l t.val) = d (l 0) :=
        (lc.comp_continuous l.continuous).apply_eq_of_preconnectedSpace _ _
      rw [raisedRoot_proj,eq,wt]
    _ = 0 := by rw [← Finset.sum_smul,z,zero_smul]
end Oriented
end SurfaceConcordance.Raised
