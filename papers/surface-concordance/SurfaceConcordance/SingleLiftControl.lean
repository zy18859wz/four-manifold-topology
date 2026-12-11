import SurfaceConcordance.SingleApproximation
import SurfaceConcordance.SpatialVanishing

/-! Approximation also controls the lift with prescribed initial value. The
graph of the original map determines the local sheet at *each* source point. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff

theorem graph_control {P Y : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace Y]
    (a : C(P,Y)) {O : Set C(P,Y)} (h : O ∈ 𝓝 a) :
    ∃ W : Set (P × Y), IsOpen W ∧ (∀ z, (z,a z) ∈ W) ∧
      ∀ b : C(P,Y), (∀ z, (z,b z) ∈ W) → b ∈ O := by
  obtain ⟨D,fd,cond,sub⟩ := ContinuousMap.mem_nhds_iff.mp h
  let tube (k : Set P × Set Y) : Set (P × Y) := {w | w.1 ∉ k.1 ∨ w.2 ∈ k.2}
  refine ⟨⋂ k ∈ D, tube k,fd.isOpen_biInter ?_,?_,?_⟩
  · rintro ⟨K,U⟩ hk
    have info := cond K U hk
    exact (info.1.isClosed.isOpen_compl.preimage continuous_fst).union
      (info.2.1.preimage continuous_snd)
  · intro z
    refine mem_iInter₂.mpr ?_
    rintro ⟨K,U⟩ hk
    exact or_iff_not_imp_left.mpr fun hz => (cond K U hk).2.2 (not_not.mp hz)
  · intro b hb
    apply sub
    intro K U hk z hz
    exact (mem_iInter₂.mp (hb z) (K,U) hk).resolve_left (not_not.mpr hz)

variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
  {f g : C(S,X)} (A : Track f g) (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
  (F : C(S,E)) (hf : (p : E → X) ∘ F = f)

/-- Combine the spatial lift with the true target time of the given track. -/
def liftedMap : C(S × I,E × I) := (A.liftFrom p hp F hf).prodMk (ContinuousMap.snd.comp A.map)

theorem spacetime_liftedMap : SpatialCount.spacetime p (liftedMap A p hp F hf) = A.map :=
  ContinuousMap.ext fun z => Prod.ext (A.liftFrom_projects p hp F hf z) rfl

variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X]

/-- An open graph constraint on the prescribed lift is forced by a sufficiently
small open graph constraint downstairs. In particular there is no independent
choice of a deck transform after the perturbation. -/
theorem lifted_graph_control (O : Set ((S × I) × E × I)) (opO : IsOpen O)
    (contains : ∀ z, (z,liftedMap A p hp F hf z) ∈ O) :
    ∃ W : Set ((S × I) × X × I), IsOpen W ∧ (∀ z, (z,A.map z) ∈ W) ∧
      ∀ B : Track f g, (∀ z, (z,B.map z) ∈ W) → ∀ z, (z,liftedMap B p hp F hf z) ∈ O := by
  obtain ⟨U,op,diag,h,hz,ho,fix⟩ := External.short_paths (Euc 4) X
  let P (w : (S × I) × X × I) := ((A.map w.1).1,w.2.1)
  have cp : Continuous P := (A.map.continuous.comp continuous_fst).fst.prodMk continuous_snd.fst
  let D := P ⁻¹' U
  have opD : IsOpen D := op.preimage cp
  let q : C(D,U) := ⟨fun w => ⟨P w.val,w.property⟩,
    (cp.comp continuous_subtype_val).subtype_mk _⟩
  let H := h.comp (.prodMap (.id I) q)
  let L : C(D,E) := (A.liftFrom p hp F hf).comp ⟨fun w => w.val.1,continuous_subtype_val.fst⟩
  have h₀ (w : D) : H (0,w) = p (L w) :=
    (hz (q w)).trans (A.liftFrom_projects p hp F hf w.val.1).symm
  let R := hp.liftHomotopy H L h₀
  have rfix (w : D) (e : A.map w.val.1 = w.val.2) : R (1,w) = L w := by
    have c (r : I) : p (R (r,w)) = (A.map w.val.1).1 :=
      (congrFun (hp.liftHomotopy_lifts H L h₀) (r,w)).trans (fix (q w) r (congrArg Prod.fst e))
    exact (hp.const_of_comp (R.continuous.comp (continuous_id.prodMk continuous_const))
      (fun a b => (c a).trans (c b).symm) 1 0).trans (hp.liftHomotopy_zero H L h₀ w)
  let out (w : D) := (w.val.1,R (1,w),w.val.2.2)
  have co : Continuous out := continuous_subtype_val.fst.prodMk
    ((R.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_subtype_val.snd.snd)
  let W := Subtype.val '' (out ⁻¹' O)
  refine ⟨W,opD.isOpenMap_subtype_val _ (opO.preimage co),?_,?_⟩
  · intro z
    let w : D := ⟨(z,A.map z),diag _⟩
    refine ⟨w,?_,rfl⟩
    change (w.val.1,R (1,w),w.val.2.2) ∈ O
    rw [rfix w rfl]
    exact contains z
  · intro B hb
    have mem (z : S × I) : (z,B.map z) ∈ D := by
      obtain ⟨w,_,eq⟩ := hb z
      exact eq ▸ w.property
    let σ : C(S × I,D) := ⟨fun z => ⟨(z,B.map z),mem z⟩,
      (continuous_id.prodMk B.map.continuous).subtype_mk _⟩
    let Q := R.comp ((ContinuousMap.const _ 1).prodMk σ)
    have eq : Q = B.liftFrom p hp F hf := by
      apply B.liftFrom_unique p hp F hf
      · intro z
        exact (congrFun (hp.liftHomotopy_lifts H L h₀) (1,σ z)).trans (ho (q (σ z)))
      · intro x
        have e := (A.bottom.self_of_nhds x).trans (B.bottom.self_of_nhds x).symm
        exact (rfix (σ (x,0)) e).trans (A.liftFrom_start p hp F hf x)
    intro z
    obtain ⟨w,hw,ew⟩ := hb z
    have ev : w = σ z := Subtype.ext ew
    subst w
    change (z,Q z,(B.map z).2) ∈ O at hw
    rw [eq] at hw
    exact hw

variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]

theorem exists_generic_lift (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    {P : C(S × I,E × I) → Prop} (close : ∀ᶠ L in 𝓝 (liftedMap A p hp F hf), P L) :
    ∃ B : Track f g, RelEnds A B ∧ Generic B ∧ P (liftedMap B p hp F hf) := by
  obtain ⟨O,op,inside,small⟩ := graph_control (liftedMap A p hp F hf) (O:={L | P L}) close
  obtain ⟨W,ow,contains,ctrl⟩ := lifted_graph_control A p hp F hf O op inside
  obtain ⟨B,h,t,m⟩ := exists_generic_in A fi gi sf sg W ow contains
  exact ⟨B,h,t,small _ (ctrl B m)⟩
end SurfaceConcordance.Geometric
