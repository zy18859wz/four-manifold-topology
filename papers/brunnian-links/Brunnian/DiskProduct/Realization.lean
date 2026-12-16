module

public import Brunnian.DiskProduct.Tubes
public import Brunnian.DiskProduct.BaseChange

/-!
# The double inside the four-sphere

A point in both hemisphere images has a unique preimage on their common
boundary. Thus removing the two copies of each open tube produces exactly
the closed double of the standard product exterior along P. No compatibility
of normal derivatives of the two charts is needed for this topological result.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Topology Relative FundamentalGroup

theorem common (d : DoubleChart) {p q : V} (hp : p ∈ disk 4) (hq : q ∈ disk 4) :
    d.north p = d.south q ↔ p = q ∧ p ∈ sphere 3 := by
  constructor
  · intro e
    have h := (on_equator d.northDiff hp).mp ⟨d.northDiff.maps hp,e.symm ▸ d.southDiff.maps hq⟩
    exact ⟨d.southDiff.inj hp hq ((d.same h).symm.trans e),h⟩
  · rintro ⟨rfl,h⟩
    exact d.same h

namespace Holes
variable {ι : Type} (H : Holes ι) (d : DoubleChart)

def openTube (i : ι) := H.tube d.north i '' normalOpen ∪ H.tube d.south i '' normalOpen
def whole : Region := sphere 4 \ ⋃ i, H.openTube d i

theorem cross {p q : H.R × Disk} :
    H.half d.north p = H.half d.south q ↔
      p = q ∧ (p.1 ∈ H.outer ∨ ‖p.2.val‖ = 1) := by
  rw [half,half,comp_apply,comp_apply,common d (H.rounded_mem _) (H.rounded_mem _),
    H.rounded_injective.eq_iff,H.face]

theorem cover : H.whole d = range (H.half d.north) ∪ range (H.half d.south) := by
  rw [H.range_half d.northDiff,H.range_half d.southDiff,whole,← Relative.union]
  ext y
  constructor
  · rintro ⟨hp|hp,hn⟩
    · left
      exact ⟨hp,fun h => hn (mem_iUnion.mpr (let ⟨i,a⟩ := mem_iUnion.mp h; ⟨i,Or.inl a⟩))⟩
    · right
      exact ⟨hp,fun h => hn (mem_iUnion.mpr (let ⟨i,a⟩ := mem_iUnion.mp h; ⟨i,Or.inr a⟩))⟩
  · rintro (⟨hp,hn⟩|⟨hp,hn⟩)
    · refine ⟨Or.inl hp,fun h => ?_⟩
      obtain ⟨i,hi|⟨q,hq,rfl⟩⟩ := mem_iUnion.mp h
      · exact hn (mem_iUnion.mpr ⟨i,hi⟩)
      obtain ⟨p,hp,he⟩ := d.northDiff.onto hp
      have b := Fibers.maps_round (H.affine_maps i hq.1).1
      obtain ⟨a,c⟩ := (common d hp b).mp he
      exact hn (mem_iUnion.mpr ⟨i,q,hq,d.same (by rw [comp_apply,← a];exact c)⟩)
    · refine ⟨Or.inr hp,fun h => ?_⟩
      obtain ⟨i,⟨p,hp',rfl⟩|hi⟩ := mem_iUnion.mp h
      · obtain ⟨q,hq,he⟩ := d.southDiff.onto hp
        have b := Fibers.maps_round (H.affine_maps i hp'.1).1
        have c := ((common d b hq).mp he.symm).2
        exact hn (mem_iUnion.mpr ⟨i,p,hp',(d.same c).symm⟩)
      exact hn (mem_iUnion.mpr ⟨i,hi⟩)

def north : C(H.R × Disk,H.whole d) :=
  ⟨fun p => ⟨_,(H.cover d).ge (Or.inl (mem_range_self p))⟩,
    (H.half_cont d.northDiff).subtype_mk _⟩

def south : C(H.R × Disk,H.whole d) :=
  ⟨fun p => ⟨_,(H.cover d).ge (Or.inr (mem_range_self p))⟩,
    (H.half_cont d.southDiff).subtype_mk _⟩

def double : Double H.outer (H.whole d) where
  north := H.north d
  south := H.south d
  nn := by
    let _ := isCompact_iff_compactSpace.mp H.compact
    exact (H.north d).continuous.isClosedEmbedding fun _ _ e =>
      H.half_inj d.northDiff (congrArg Subtype.val e)
  ss := by
    let _ := isCompact_iff_compactSpace.mp H.compact
    exact (H.south d).continuous.isClosedEmbedding fun _ _ e =>
      H.half_inj d.southDiff (congrArg Subtype.val e)
  cover y := by
    rcases (H.cover d).le y.property with ⟨p,e⟩|⟨p,e⟩
    · exact Or.inl ⟨p,Subtype.ext e⟩
    · exact Or.inr ⟨p,Subtype.ext e⟩
  glue p q := by rw [Subtype.ext_iff];exact H.cross d

theorem drilled_double [Finite ι] (p : H.R × Disk) :
    Bijective (map (H.north d) p) ∧ Bijective (map (H.south d) p) :=
  H.double_groups (H.double d) p

end Holes
end Brunnian.DiskProduct
