import SurfaceConcordance.SevenTubeSmooth

/-! A common attachment site disjoint from an original basepoint, with
one access path in the protected region for every member of the family. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]

theorem choose_source (v : S) (Z : Set S) (op : IsOpen Z) (hv : v ∈ Z) :
    ∃ (s : S) (p : Path v s) (O R : Set S),s ≠ v ∧ s ∈ Z ∧
      (∀ t,p t ∈ Z) ∧ IsOpen O ∧ IsOpen R ∧ s ∈ O ∧ v ∈ R ∧ O ⊆ Z ∧ R ⊆ Z ∧ Disjoint O R := by
  obtain ⟨j,center,inj,ej,sub⟩ := source_chart v Z op hv
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  have ne : j x ≠ v := fun e => hx (inj (e.trans center.symm))
  obtain ⟨O,R,o,r,l,m,h⟩ := t2_separation ne
  let p := ((PathConnectedSpace.somePath (0:V) x).map ej.smooth.continuous).cast center.symm rfl
  have mem : j x ∈ Z := sub ⟨x,rfl⟩
  exact ⟨j x,p,O ∩ Z,R ∩ Z,ne,mem,fun t => sub ⟨_,rfl⟩,o.inter op,r.inter op,⟨l,mem⟩,⟨m,hv⟩,
    inter_subset_right,inter_subset_right,h.mono inter_subset_left inter_subset_left⟩

end SurfaceConcordance.Handle
