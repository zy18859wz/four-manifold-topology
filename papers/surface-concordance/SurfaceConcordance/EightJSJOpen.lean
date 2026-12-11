import SurfaceConcordance.EightJSJDefinition

/-! The actual cut-open space, with both closed half collars and the
exact equivalence relation of the map back to the original manifold. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X ι : Type} [TopologicalSpace X] {P K : Set X} {t : ι → C(Tor,X)}

def TwoRegions (P K : Set X) (t : ι → C(Tor,X)) : Prop :=
  IsClosed P ∧ IsClosed K ∧ IsConnected P ∧ IsConnected K ∧
    P ∪ K = univ ∧ P ∩ K = ⋃ i, range (t i) ∧
    ∀ i, ∃ b : C(I × Tor,X), IsClosedEmbedding b ∧ (∀ z,b (Concat.mid,z) = t i z) ∧
      (∀ r : I, ∀ z, r.val < 1/2 → b (r,z) ∉ K) ∧
      (∀ r : I, ∀ z, 1/2 < r.val → b (r,z) ∉ P)

def reglue (P K : Set X) : C(↥P ⊕ ↥K,X) :=
  ⟨Sum.elim Subtype.val Subtype.val,continuous_subtype_val.sumElim continuous_subtype_val⟩

theorem cut_open (h : TwoRegions P K t) : CutOpen t (reglue P K) := by
  obtain ⟨_,_,_,_,cover,common,charts⟩ := h
  have all (x : X) : x ∈ P ∨ x ∈ K := show x ∈ P ∪ K by rw [cover]; trivial
  refine ⟨?_,?_,?_⟩
  · intro x
    rcases all x with p|k
    · exact ⟨.inl ⟨x,p⟩,rfl⟩
    · exact ⟨.inr ⟨x,k⟩,rfl⟩
  · rw [← common]
    rintro (x|x) hx (y|y) hy e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (hx ⟨x.property,e.symm ▸ y.property⟩).elim
    · exact (hx ⟨e.symm ▸ y.property,x.property⟩).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  intro i
  obtain ⟨b,emb,mid,before,after⟩ := charts i
  have both (z : Tor) : b (Concat.mid,z) ∈ P ∩ K := by
    rw [common,mid]
    exact mem_iUnion.mpr ⟨i,mem_range_self _⟩
  have left (z : Side true × Tor) : b (z.1.val,z.2) ∈ P := by
    have le : z.1.val.val ≤ 1/2 := z.1.property
    rcases le.eq_or_lt with eq|lt
    · rw [show z.1.val = Concat.mid from Subtype.ext eq]
      exact (both z.2).1
    · exact (all _).resolve_right (before _ _ lt)
  have right (z : Side false × Tor) : b (z.1.val,z.2) ∈ K := by
    have le : 1/2 ≤ z.1.val.val := z.1.property
    rcases le.eq_or_lt with eq|lt
    · rw [show z.1.val = Concat.mid from Subtype.ext eq.symm]
      exact (both z.2).2
    · exact (all _).resolve_left (after _ _ lt)
  have c (i : Bool) : Continuous (fun z : Side i × Tor => b (z.1.val,z.2)) :=
    b.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let l : C(Side true × Tor,↥P ⊕ ↥K) :=
    ⟨fun z => .inl ⟨_,left z⟩,continuous_inl.comp ((c true).subtype_mk left)⟩
  let r : C(Side false × Tor,↥P ⊕ ↥K) :=
    ⟨fun z => .inr ⟨_,right z⟩,continuous_inr.comp ((c false).subtype_mk right)⟩
  refine ⟨b,l,r,emb,mid,fun _ _ => rfl,fun _ _ => rfl,fun z h => Sum.inl_ne_inr h,?_⟩
  rintro z (y|y) e
  · exact .inl (congrArg Sum.inl (Subtype.ext (e.trans (mid z).symm)))
  · exact .inr (congrArg Sum.inr (Subtype.ext (e.trans (mid z).symm)))

theorem admissible_of_two [T2Space X] [CompactSpace X] (h : TwoRegions P K t)
    (inc : IncompressibleSystem t) {rp : Setoid ↥P} {rk : Setoid ↥K}
    (hp : Seifert rp) (hk : Seifert rk) : Admissible t := by
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp h.1.isCompact
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp h.2.1.isCompact
  refine ⟨inc,↥P ⊕ ↥K,inferInstance,inferInstance,inferInstance,reglue P K,cut_open h,?_⟩
  rintro (p|k)
  · exact ⟨↥P,inferInstance,isConnected_iff_connectedSpace.mp h.2.2.1,
      ⟨Sum.inl,continuous_inl⟩,.inl,isOpenMap_inl.isOpen_range,⟨p,rfl⟩,.inr ⟨rp,hp⟩⟩
  · exact ⟨↥K,inferInstance,isConnected_iff_connectedSpace.mp h.2.2.2.1,
      ⟨Sum.inr,continuous_inr⟩,.inr,isOpenMap_inr.isOpen_range,⟨k,rfl⟩,.inr ⟨rk,hk⟩⟩

theorem two_regions : TwoRegions (range piece) other cut :=
  ⟨piece_closed.isClosed_range,closed_other,piece_connected.isConnected,other_connected.isConnected,
    whole,common,fun i => ⟨collar i,collar_closed i,collar_center i,collar_before i,collar_after i⟩⟩

theorem incompressible : IncompressibleSystem cut := by
  refine ⟨?_,fun i => ⟨(cut i).continuous.isClosedEmbedding (fun _ _ e => (cut_unique e).2),cut_pi i⟩⟩
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact ne (cut_unique h.symm).1

end SurfaceConcordance.GraphBuild.Cut
