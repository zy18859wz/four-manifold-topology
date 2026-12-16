module

public import Brunnian.DiskProduct.Cap
public import Brunnian.Geometry.Cone

/-!
# Topological product neighborhoods of the doubled disk link

Each pair of half-tubes gives a single embedded D² × S² in S⁴. Its
zero section is exactly the cap of the two standard disks. Removing
the intrinsic open tubes gives the compact product double. Across
the equator we assert a homeomorphism onto the image.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct.Holes
open Set Function Relative

variable {ι : Type} (H : Holes ι) (d : DoubleChart) {p q : V} {i j : ι}

def doubled (i : ι) (p : V) : V :=
  if 0 ≤ p 4 then H.tube d.north i (drop p) else H.tube d.south i (drop p)

theorem touch (hp : p ∈ cap) (i : ι) :
    H.tube d.north i (drop p) = H.tube d.south i (drop p) ↔ p 4 = 0 := by
  have h := Fibers.maps_round (H.affine_maps i (drop_mem hp)).1
  rw [tube,tube,comp_apply,comp_apply,comp_apply,comp_apply,common d h h,and_iff_right rfl]
  rw [← on_equator d.northDiff h]
  exact ((H.disk_tubes d.northDiff).proper i _ (drop_mem hp)).trans (drop_edge hp)

theorem doubledN (h : 0 ≤ p 4) (i : ι) : H.doubled d i p = H.tube d.north i (drop p) :=
  ite_eq_left h

theorem doubledS (hp : p ∈ cap) (h : p 4 ≤ 0) (i : ι) :
    H.doubled d i p = H.tube d.south i (drop p) := by
  by_cases k : 0 ≤ p 4
  · exact (H.doubledN d k i).trans ((H.touch d hp i).mpr (le_antisymm h k))
  · exact ite_eq_right k

theorem continuous_doubled (i : ι) : ContinuousOn (H.doubled d i) cap := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have c {f W} (h : IsDiff f (disk 4) W) :
      Continuous (fun x : cap => H.tube f i (drop x.val)) :=
    (H.tube_emb h i).smooth.continuousOn.comp_continuous
      (drop_cont.comp continuous_subtype_val) (fun x => drop_mem x.property)
  exact (c d.northDiff).if_le (c d.southDiff) continuous_const
    ((continuous_apply 4).comp continuous_subtype_val)
    (fun x e => (H.touch d x.property i).mpr e.symm)

theorem doubled_maps (i : ι) : MapsTo (H.doubled d i) cap (sphere 4) := by
  intro x hx
  rcases le_total 0 (x 4) with h|h
  · rw [H.doubledN d h]
    exact plus_sub ((H.tube_emb d.northDiff i).maps (drop_mem hx))
  · rw [H.doubledS d hx h]
    exact minus_sub ((H.tube_emb d.southDiff i).maps (drop_mem hx))

theorem tube_collision {f W} (h : IsDiff f (disk 4) W) (hp : p ∈ cap) (hq : q ∈ cap)
    (e : H.tube f i (drop p) = H.tube f j (drop q)) : i = j ∧ drop p = drop q := by
  have n : i = j := by
    by_contra c
    exact disjoint_left.mp (H.tube_disjoint h c) ⟨_,drop_mem hp,e⟩ ⟨_,drop_mem hq,rfl⟩
  subst j
  exact ⟨rfl,(H.tube_emb h i).inj (drop_mem hp) (drop_mem hq) e⟩

theorem opposite (hp : p ∈ cap) (hq : q ∈ cap)
    (e : H.tube d.north i (drop p) = H.tube d.south j (drop q)) : i = j ∧ p = q := by
  have a := (H.tube_emb d.northDiff i).maps (drop_mem hp)
  have b := (H.tube_emb d.southDiff j).maps (drop_mem hq)
  have u : H.tube d.north i (drop p) ∈ equator := ⟨a,e.symm ▸ b⟩
  have z := (drop_edge hp).mp (((H.disk_tubes d.northDiff).proper i _ (drop_mem hp)).mp u)
  obtain ⟨k,l⟩ := H.tube_collision d.southDiff hp hq (((H.touch d hp i).mpr z).symm.trans e)
  exact ⟨k,drop_unique hp hq l (by rw [z,zero_mul])⟩

theorem joint_injective (hp : p ∈ cap) (hq : q ∈ cap)
    (e : H.doubled d i p = H.doubled d j q) : i = j ∧ p = q := by
  rcases le_total 0 (p 4) with a|a <;> rcases le_total 0 (q 4) with b|b
  · rw [H.doubledN d a,H.doubledN d b] at e
    obtain ⟨m,n⟩ := H.tube_collision d.northDiff hp hq e
    exact ⟨m,drop_unique hp hq n (mul_nonneg a b)⟩
  · rw [H.doubledN d a,H.doubledS d hq b] at e
    exact H.opposite d hp hq e
  · rw [H.doubledS d hp a,H.doubledN d b] at e
    exact (H.opposite d hq hp e.symm).imp Eq.symm Eq.symm
  · rw [H.doubledS d hp a,H.doubledS d hq b] at e
    obtain ⟨m,n⟩ := H.tube_collision d.southDiff hp hq e
    exact ⟨m,drop_unique hp hq n (mul_nonneg_of_nonpos_of_nonpos a b)⟩

theorem top_embedding (i : ι) : TopIso (H.doubled d i) cap (H.doubled d i '' cap) :=
  TopIso.of_compact compact_cap (H.continuous_doubled d i) (mapsTo_image _ _)
    (fun _ hp _ hq e => (H.joint_injective d hp hq e).2) Subset.rfl

theorem separated : Pairwise (fun i j => Disjoint (H.doubled d i '' cap) (H.doubled d j '' cap)) := by
  intro i j n
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  exact n (H.joint_injective d hp hq e.symm).1

theorem doubled_image (i : ι) {Z : Region} (h : Z ⊆ block) :
    H.doubled d i '' {p ∈ cap | drop p ∈ Z} =
      H.tube d.north i '' Z ∪ H.tube d.south i '' Z := by
  ext y
  constructor
  · rintro ⟨p,⟨hp,hz⟩,rfl⟩
    rcases le_total 0 (p 4) with a|a
    · exact Or.inl ⟨_,hz,(H.doubledN d a i).symm⟩
    · exact Or.inr ⟨_,hz,(H.doubledS d hp a i).symm⟩
  · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · obtain ⟨x,hx,a,rfl⟩ := (drop_lift (h hp)).1
      exact ⟨_,⟨hx,hp⟩,H.doubledN d a i⟩
    · obtain ⟨x,hx,a,rfl⟩ := (drop_lift (h hp)).2
      exact ⟨_,⟨hx,hp⟩,H.doubledS d hx a i⟩

theorem doubled_core (i : ι) : H.doubled d i '' belt = d.capWith H.Δ H.Δ i := by
  rw [drop_belt,H.doubled_image d i (show core ⊆ block from fun _ h => h.1),
    H.tube_center,H.tube_center]
  rfl

theorem doubled_int (i : ι) : H.doubled d i '' int4 cap = H.openTube d i := by
  rw [drop_inside,H.doubled_image d i (show normalOpen ⊆ block from fun _ h => h.1)]
  rfl

theorem whole_drill : H.whole d = drill cap (sphere 4) (H.doubled d) := by
  simp only [whole,drill,H.doubled_int]

end Brunnian.DiskProduct.Holes
