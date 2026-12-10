import EmbeddedSurfaces.Geometry.SeedHorizontalLoops

/-! In the very annular coordinates used for the preliminary replacements,
choose positive widths simultaneously avoiding all nonincident horizontal
generators on both pages. -/
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency true
namespace EmbeddedSurfaces.Geometry.Seed.Horizontal
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

private theorem width {K : Set (surface g)} (hK : IsCompact K) (j : Fin g)
    (miss : ∀ z : Circle, (DiskAccess.annulus p L j).symm (z,0) ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z u, |u| ≤ δ → (DiskAccess.annulus p L j).symm (z,u) ∉ K := by
  let U := (DiskAccess.annulus p L j).symm ⁻¹' Kᶜ
  have op : IsOpen U := hK.isClosed.isOpen_compl.preimage (DiskAccess.write_cont p L j)
  have hp : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨z,u⟩ ⟨_,hu⟩
    have hu0 : u=0 := mem_singleton_iff.mp hu
    subst u
    exact miss z
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op hp
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hB 0 (h0 (mem_singleton 0))
  refine ⟨ε/2,half_pos hε,fun z u hu => hAB ⟨hA (mem_univ z),he ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_0_eq_abs]
  exact lt_of_le_of_lt hu (half_lt_self hε)

variable (a : Fin g → Rim.LongArc) (s : ∀ i, Rim.Cutoff (a i))
    (q : DiskAccess.outside p L (SectionTracks.widths a s)) (angle : Fin g → Circle)

/-- One width per disk works for the complete finite collection of other
based loop representatives on both actual pages, including their accesses. -/
theorem avoids_other_bands :
    ∃ δ : Fin g → ℝ, (∀ j, 0 < δ j) ∧
      ∀ (i j : Fin g), i ≠ j → ∀ t z u, |u| ≤ δ j →
        let x := horizontalLoop p L a s q i (angle i) t
        (DiskAccess.annulus p L j).symm (z,u) ≠ upper g x ∧
        (DiskAccess.annulus p L j).symm (z,u) ≠ lower g x := by
  let path (i : Fin g) := horizontalLoop p L a s q i (angle i)
  let K (j : Fin g) := ⋃ i : {i : Fin g // i ≠ j},
    range (fun t => upper g (path i.val t)) ∪ range (fun t => lower g (path i.val t))
  have hc j : IsCompact (K j) := isCompact_iUnion fun i => (isCompact_range
    ((upper g).continuous.comp (path i.val).continuous)).union (isCompact_range
    ((lower g).continuous.comp (path i.val).continuous))
  have miss (j : Fin g) (z : Circle) : (DiskAccess.annulus p L j).symm (z,0) ∉ K j := by
    rintro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have mem : ((DiskAccess.annulus p L j).symm (z,0)).val ∈ range (VerticalDisk.diskMap j) :=
      ⟨⟨Cycles.vector z,(Cycles.vector_sq z).le⟩,
        congrArg Subtype.val (DiskChart.central_curve j p L z).symm⟩
    rcases hi with ⟨t,e⟩ | ⟨t,e⟩
    · exact i.property ((pages_cross p L a s q i.val j (angle i) t).1.mp (show _ from (congrArg (fun x : surface g => x.val ∈ range (VerticalDisk.diskMap j)) e).mpr mem)).1.symm
    · exact i.property ((pages_cross p L a s q i.val j (angle i) t).2.mp (show _ from (congrArg (fun x : surface g => x.val ∈ range (VerticalDisk.diskMap j)) e).mpr mem)).1.symm
  choose δ pos away using fun j => width p L (hc j) j (miss j)
  refine ⟨δ,pos,fun i j hij t z u hu => ?_⟩
  have no := away j z u hu
  constructor
  · intro e
    exact no (mem_iUnion.mpr ⟨⟨i,hij⟩,Or.inl ⟨t,e.symm⟩⟩)
  · intro e
    exact no (mem_iUnion.mpr ⟨⟨i,hij⟩,Or.inr ⟨t,e.symm⟩⟩)

end EmbeddedSurfaces.Geometry.Seed.Horizontal
