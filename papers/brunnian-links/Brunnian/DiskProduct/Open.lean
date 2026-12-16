module

public import Brunnian.DiskProduct.Shrinking
public import Brunnian.DiskProduct.CompactTest

/-!
# The two inclusions on the unfilled complements

The compact product calculation passes to the complements of the disks
and spheres themselves. A loop or a based homotopy has compact image,
hence it occurs in one of the compact exteriors. This argument uses
neither collars nor a global deformation retraction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function FundamentalGroup Relative

/-- The literal inclusion exists and gives an isomorphism at every basepoint. -/
def PiIso (A B : Region) : Prop :=
  ∃ h : A ⊆ B, ∀ x, Bijective (map (ContinuousMap.inclusion h) x)

theorem PiIso.at_point {A B : Region} (p : PiIso A B) (h : A ⊆ B) (x : A) :
    Bijective (map (ContinuousMap.inclusion h) x) := p.choose_spec x

variable {ι : Type}

namespace Holes
variable (H : Holes ι) (d : DoubleChart)

theorem north_cut : H.whole d ∩ plus = raw (H.tube d.north) := by
  ext x
  constructor
  · rintro ⟨⟨_,n⟩,a⟩
    exact ⟨a,fun h => n (mem_iUnion.mpr (let ⟨i,b⟩ := mem_iUnion.mp h;⟨i,Or.inl b⟩))⟩
  · exact fun a => ⟨H.north_sub d a,a.1⟩

theorem south_cut : H.whole d ∩ minus = H.side d.south minus := by
  ext x
  constructor
  · rintro ⟨⟨_,n⟩,a⟩
    exact ⟨a,fun h => n (mem_iUnion.mpr (let ⟨i,b⟩ := mem_iUnion.mp h;⟨i,Or.inr b⟩))⟩
  · exact fun a => ⟨H.south_sub d a,a.1⟩

variable [Finite ι]

theorem open_north : PiIso (H.outside d ∩ plus) (H.outside d) := by
  refine ⟨inter_subset_left,compact_test _ fun K s k => ?_⟩
  obtain ⟨G,e,a⟩ := H.enclose d k s
  have t : G.whole d ⊆ H.outside d := by
    have u := G.compact_sub d
    rw [outside,e] at u
    exact u
  exact ⟨_,_,G.north_sub d,fun _ h => ⟨t (G.north_sub d h),h.1⟩,t,
    fun _ h => (G.north_cut d).le ⟨a h.1,h.2.2⟩,a,(G.halves_iso d).1⟩

theorem open_south : PiIso (H.outside d ∩ minus) (H.outside d) := by
  refine ⟨inter_subset_left,compact_test _ fun K s k => ?_⟩
  obtain ⟨G,e,a⟩ := H.enclose d k s
  have t : G.whole d ⊆ H.outside d := by
    have u := G.compact_sub d
    rw [outside,e] at u
    exact u
  exact ⟨_,_,G.south_sub d,fun _ h => ⟨t (G.south_sub d h),h.1⟩,t,
    fun _ h => (G.south_cut d).le ⟨a h.1,h.2.2⟩,a,(G.halves_iso d).2⟩

theorem open_seam : PiIso ((H.outside d ∩ plus) ∩ equator) (H.outside d ∩ plus) := by
  refine ⟨inter_subset_left,compact_test _ fun K s k => ?_⟩
  obtain ⟨G,e,a⟩ := H.enclose d k (s.trans inter_subset_left)
  have t : G.whole d ⊆ H.outside d := by
    have u := G.compact_sub d
    rw [outside,e] at u
    exact u
  have v : raw (G.tube d.north) ⊆ H.outside d ∩ plus :=
    fun _ h => ⟨t (G.north_sub d h),h.1⟩
  have c : K ⊆ raw (G.tube d.north) := fun _ h =>
    (G.north_cut d).le ⟨a h,(s h).2⟩
  exact ⟨G.seam d.north,raw (G.tube d.north),inter_subset_left,
    fun _ h => ⟨v h.1,h.2⟩,v,fun _ h => ⟨c h.1,h.2.2⟩,c,G.seam_iso d.northDiff⟩

end Holes

variable {L : ι → Region} (p : ParallelDisks L) (d : DoubleChart)

def sphereComplement (d : DoubleChart) (L : ι → Region) :=
  sphere 4 \ ⋃ i, d.capWith L L i

theorem front_cut (s : ∀ i, L i ⊆ disk 4) :
    sphereComplement d L ∩ plus = plus \ ⋃ i, d.north '' L i := by
  ext y
  constructor
  · rintro ⟨⟨_,a⟩,b⟩
    exact ⟨b,fun h => a (mem_iUnion.mpr (let ⟨i,u⟩ := mem_iUnion.mp h;⟨i,Or.inl u⟩))⟩
  · rintro ⟨a,b⟩
    refine ⟨⟨plus_sub a,fun h => ?_⟩,a⟩
    obtain ⟨i,u|⟨x,hx,rfl⟩⟩ := mem_iUnion.mp h
    · exact b (mem_iUnion.mpr ⟨i,u⟩)
    obtain ⟨z,hz,e⟩ := d.northDiff.onto a
    obtain ⟨rfl,_⟩ := (common d hz (s i hx)).mp e
    exact b (mem_iUnion.mpr ⟨i,z,hx,e⟩)

theorem back_cut (s : ∀ i, L i ⊆ disk 4) :
    sphereComplement d L ∩ minus = minus \ ⋃ i, d.south '' L i := by
  ext y
  constructor
  · rintro ⟨⟨_,a⟩,b⟩
    exact ⟨b,fun h => a (mem_iUnion.mpr (let ⟨i,u⟩ := mem_iUnion.mp h;⟨i,Or.inr u⟩))⟩
  · rintro ⟨a,b⟩
    refine ⟨⟨minus_sub a,fun h => ?_⟩,a⟩
    obtain ⟨i,⟨x,hx,rfl⟩|u⟩ := mem_iUnion.mp h
    · obtain ⟨z,hz,e⟩ := d.southDiff.onto a
      obtain ⟨rfl,_⟩ := (common d (s i hx) hz).mp e.symm
      exact b (mem_iUnion.mpr ⟨i,x,hx,e⟩)
    exact b (mem_iUnion.mpr ⟨i,u⟩)

variable [Finite ι]
include p in
theorem parallel_open_groups :
    PiIso (plus \ ⋃ i, d.north '' L i) (sphereComplement d L) ∧
    PiIso (minus \ ⋃ i, d.south '' L i) (sphereComplement d L) ∧
    PiIso ((plus \ ⋃ i, d.north '' L i) ∩ equator) (plus \ ⋃ i, d.north '' L i) := by
  obtain ⟨H,e,_,_,_,a⟩ := match_charts p d (ε := 1) zero_lt_one
  have k : H.outside e = sphereComplement d L := by rw [Holes.outside,a];rfl
  obtain ⟨_,_,_,_,_,s,_⟩ := p
  rw [← front_cut d s,← back_cut d s,← k]
  exact ⟨H.open_north e,H.open_south e,H.open_seam e⟩

end Brunnian.DiskProduct
