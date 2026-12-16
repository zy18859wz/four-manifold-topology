module

public import Brunnian.DiskProduct.Inclusions

/-!
# The common subspaces in the two gluings

The outer boundary of R is the full unit circle. The common points
of the two pieces of P are exactly the pairs of circle points.
The intersection of the two drilled halves is precisely this P
in hemisphere coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative Topology

theorem first_inj {X : Type} [TopologicalSpace X] (B : Set X) :
    Injective (first B) := by
  intro p q h
  have e := congrArg (boundary B) h
  exact Prod.ext (congrArg (fun w : X × Disk => w.1) e)
    (Subtype.ext (congrArg (fun w : X × Disk => w.2.val) e))

theorem second_inj {X : Type} [TopologicalSpace X] (B : Set X) :
    Injective (second B) := by
  intro p q h
  have e := congrArg (boundary B) h
  exact Prod.ext (Subtype.ext (congrArg (fun w : X × Disk => w.1) e))
    (congrArg (fun w : X × Disk => w.2) e)

theorem common_face {X : Type} [TopologicalSpace X] (B : Set X)
    (x : X × Circle) (y : B × Disk) :
    first B x = second B y ↔ x.1 = y.1.val ∧ edge x.2 = y.2 :=
  Subtype.ext_iff.trans Prod.ext_iff

theorem both_faces {X : Type} [TopologicalSpace X] (B : Set X) :
    range (first B) ∪ range (second B) = univ := by
  apply eq_univ_of_forall
  rintro ⟨⟨x,y⟩,a|b⟩
  · exact Or.inr ⟨(⟨x,a⟩,y),rfl⟩
  · have c : y.val ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere,dist_zero_right];exact b
    exact Or.inl ⟨(x,⟨y.val,c⟩),rfl⟩

namespace Holes
variable {ι : Type} (H : Holes ι)

def outerCircle : Circle ≃ₜ H.outer := by
  have a (x : H.outer) : x.val.val ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact x.property
  let f : Circle → H.outer := fun x => ⟨H.point x,H.point_mem x⟩
  let g : H.outer → Circle := fun x => ⟨x.val.val,a x⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  have d : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_val
  exact ⟨⟨f,g,fun _ => rfl,fun _ => rfl⟩,c,d⟩

theorem faces :
    IsClosedEmbedding (first H.outer) ∧ IsClosedEmbedding (second H.outer) ∧
    range (first H.outer) ∪ range (second H.outer) = univ ∧
    ∀ x y, first H.outer x = second H.outer y ↔ x.1 = y.1.val ∧ edge x.2 = y.2 := by
  let _ := isCompact_iff_compactSpace.mp H.compact
  let _ := H.outerCircle.compactSpace
  exact ⟨(first H.outer).continuous.isClosedEmbedding (first_inj _),
    (second H.outer).continuous.isClosedEmbedding (second_inj _),both_faces _,common_face _⟩

variable (d : DoubleChart)

theorem intersection : raw (H.tube d.north) ∩ H.side d.south minus = H.seam d.north := by
  rw [← H.raw_range d.northDiff,side,← H.range_half d.southDiff,← H.range_seam d.northDiff]
  ext y
  constructor
  · rintro ⟨⟨p,rfl⟩,⟨q,e⟩⟩
    exact ⟨⟨p,((H.cross d).mp e.symm).2⟩,rfl⟩
  · rintro ⟨⟨p,hp⟩,rfl⟩
    exact ⟨mem_range_self p,p,((H.cross d).mpr ⟨rfl,hp⟩).symm⟩

theorem compact_whole : IsCompact (H.whole d) := by
  let _ := isCompact_iff_compactSpace.mp H.compact
  rw [H.cover d]
  exact (isCompact_range (H.half_cont d.northDiff)).union
    (isCompact_range (H.half_cont d.southDiff))

def one (i : ι) : Holes Unit where
  q _ := H.q i
  r _ := H.r i
  pos _ := H.pos i
  small _ := H.small i
  apart a b n := (n (Subsingleton.elim a b)).elim

theorem tube_open (i : ι) :
    ∃ O : Region, IsOpen O ∧ H.openTube d i = sphere 4 ∩ O := by
  refine ⟨((H.one i).whole d)ᶜ,((H.one i).compact_whole d).isClosed.isOpen_compl,?_⟩
  have e : (H.one i).whole d = sphere 4 \ H.openTube d i := by
    have a : (⋃ j, (H.one i).openTube d j) = H.openTube d i := by
      ext x
      exact ⟨fun m => (mem_iUnion.mp m).choose_spec,fun b => mem_iUnion.mpr ⟨(),b⟩⟩
    rw [whole,a]
  rw [e]
  ext p
  constructor
  · intro a
    refine ⟨?_,fun h => h.2 a⟩
    rcases a with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact plus_sub ((H.tube_emb d.northDiff i).maps hq.1)
    · exact minus_sub ((H.tube_emb d.southDiff i).maps hq.1)
  · rintro ⟨a,b⟩
    exact by_contra fun n => b ⟨a,n⟩

end Holes
end Brunnian.DiskProduct
