module

public import Brunnian.DiskProduct.Realization

/-!
# Inclusions of the actual subspaces in the hemisphere chart

The parametrizations of the product pieces are homeomorphisms, so the
fundamental group calculations hold for the literal subset inclusions.
This includes the specified generator in the first piece.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Topology Relative FundamentalGroup Classifying

def carried {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (u : A ≃ₜ B) :
    C(A,B) := ⟨u,u.continuous⟩

theorem transfer_iso {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (u : A ≃ₜ C) (v : B ≃ₜ D)
    (f : C(A,B)) (g : C(C,D)) (e : g.comp (carried u) = (carried v).comp f)
    (h : ∀ x, Bijective (map f x)) (z : C) : Bijective (map g z) := by
  obtain ⟨x,rfl⟩ := u.surjective z
  have q : Matched (map f x) (map g (u x)) := by
    have s : Matched (map f x) (map ((carried v).comp f) x) :=
      ⟨MulEquiv.refl _,Matched.via v (f x),Matched.action_comp f (carried v) x⟩
    rw [← e] at s
    exact s.trans ⟨Matched.via u x,MulEquiv.refl _,fun l =>
      (Matched.action_comp (carried u) g x l).symm⟩
  exact q.properties.2.1.mp (h x)

namespace Holes
variable {ι : Type} (H : Holes ι) {f : V → V} {W : Region}

def side (f : V → V) (W : Region) : Region := W \ ⋃ i, H.tube f i '' normalOpen

def sideHomeo (h : IsDiff f (disk 4) W) : H.R × Disk ≃ₜ H.side f W :=
  (H.half_closed h).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (H.range_half h))

def seam (f : V → V) := raw (H.tube f) ∩ equator

theorem range_seam (h : IsDiff f (disk 4) plus) :
    range (H.half f ∘ boundary H.outer) = H.seam f := by
  rw [seam,← H.raw_range h]
  ext y
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    exact ⟨mem_range_self p,(on_equator h (H.rounded_mem p)).mpr ((H.face p).mpr hp)⟩
  · rintro ⟨⟨p,rfl⟩,a⟩
    have hp := (H.face p).mp ((on_equator h (H.rounded_mem p)).mp a)
    exact ⟨⟨p,hp⟩,rfl⟩

def seamHomeo (h : IsDiff f (disk 4) plus) : P H.outer ≃ₜ H.seam f :=
  ((H.half_closed h).isEmbedding.comp
    (show IsEmbedding (boundary H.outer) from IsEmbedding.subtypeVal)).toHomeomorph.trans
    (Homeomorph.setCongr (H.range_seam h))

def band (f : V → V) := range (H.half f ∘ boundary H.outer ∘ first H.outer)

theorem band_sub (h : IsDiff f (disk 4) plus) : H.band f ⊆ H.seam f := by
  rintro _ ⟨x,rfl⟩
  exact (H.range_seam h).le ⟨first H.outer x,rfl⟩

def bandHomeo (h : IsDiff f (disk 4) plus) : H.R × Circle ≃ₜ H.band f := by
  have a : Continuous (H.half f ∘ boundary H.outer ∘ first H.outer) :=
    (H.half_cont h).comp ((boundary H.outer).continuous.comp (first H.outer).continuous)
  have b : Injective (H.half f ∘ boundary H.outer ∘ first H.outer) := by
    intro p q e
    have z := H.half_inj h e
    exact Prod.ext (congrArg (fun w : H.R × Disk => w.1) z)
      (Subtype.ext (congrArg (fun w : H.R × Disk => w.2.val) z))
  let _ := isCompact_iff_compactSpace.mp H.compact
  exact (a.isClosedEmbedding b).isEmbedding.toHomeomorph

theorem seam_iso [Finite ι] (h : IsDiff f (disk 4) plus) (x : H.seam f) :
    Bijective (map (ContinuousMap.inclusion (show H.seam f ⊆ raw (H.tube f)
      from inter_subset_left)) x) :=
  transfer_iso (H.seamHomeo h) (H.sideHomeo h) (boundary H.outer) _ rfl
    H.exterior_groups.2.2.2 x

theorem band_surj [Finite ι] (h : IsDiff f (disk 4) plus) (z : H.band f) :
    Surjective (map (ContinuousMap.inclusion (H.band_sub h)) z) := by
  let u := H.bandHomeo h
  let v := H.seamHomeo h
  let i := ContinuousMap.inclusion (H.band_sub h)
  obtain ⟨x,rfl⟩ := u.surjective z
  intro g
  obtain ⟨p,rfl⟩ := (Matched.via v (first H.outer x)).surjective g
  obtain ⟨q,rfl⟩ := H.exterior_groups.1 x p
  refine ⟨Matched.via u x q,?_⟩
  exact (Matched.action_comp (carried u) i x q).trans
    (Matched.action_comp (first H.outer) (carried v) x q).symm

theorem band_kernel [Finite ι] (h : IsDiff f (disk 4) plus) (x : H.R) (a : ℝ) :
    (map (ContinuousMap.inclusion (H.band_sub h)) (H.bandHomeo h (x,polar a))).ker =
      Subgroup.zpowers (cls ((vertical x a).map (H.bandHomeo h).continuous)) := by
  let u := H.bandHomeo h
  let v := H.seamHomeo h
  let i := ContinuousMap.inclusion (H.band_sub h)
  let t := (x,polar a)
  let e := Matched.via u t
  let k := Matched.via v (first H.outer t)
  have eq (g) : map i (u t) (e g) = k (map (first H.outer) t g) := by
    exact (Matched.action_comp (carried u) i t g).trans
      (Matched.action_comp (first H.outer) (carried v) t g).symm
  have ke (g) : e g ∈ (map i (u t)).ker ↔ g ∈ (map (first H.outer) t).ker := by
    exact ⟨fun hg => MonoidHom.mem_ker.mpr (k.map_eq_one_iff.mp
      ((eq g).symm.trans (MonoidHom.mem_ker.mp hg))),
      fun hg => MonoidHom.mem_ker.mpr ((eq g).trans
        (k.map_eq_one_iff.mpr (MonoidHom.mem_ker.mp hg)))⟩
  ext g
  obtain ⟨q,rfl⟩ := e.surjective g
  change e q ∈ (map i (u t)).ker ↔ e q ∈ Subgroup.zpowers (e (cls (vertical x a)))
  have ck : (map (first H.outer) t).ker =
      Subgroup.zpowers (G := FundamentalGroup (H.R × Circle) t) (cls (vertical x a)) :=
    H.exterior_groups.2.2.1 x a
  rw [ke,ck,Subgroup.mem_zpowers_iff,Subgroup.mem_zpowers_iff]
  simp only [← map_zpow,e.injective.eq_iff]

variable (d : DoubleChart)

theorem north_sub : raw (H.tube d.north) ⊆ H.whole d :=
  (H.raw_range d.northDiff).ge.trans (subset_union_left.trans (H.cover d).ge)

theorem south_sub : H.side d.south minus ⊆ H.whole d :=
  (H.range_half d.southDiff).ge.trans (subset_union_right.trans (H.cover d).ge)

theorem halves_iso [Finite ι] :
    (∀ x, Bijective (map (ContinuousMap.inclusion (H.north_sub d)) x)) ∧
    (∀ x, Bijective (map (ContinuousMap.inclusion (H.south_sub d)) x)) :=
  ⟨transfer_iso (H.sideHomeo d.northDiff) (Homeomorph.refl _) (H.north d) _ rfl
      (fun p => (H.drilled_double d p).1),
    transfer_iso (H.sideHomeo d.southDiff) (Homeomorph.refl _) (H.south d) _ rfl
      (fun p => (H.drilled_double d p).2)⟩

end Holes
end Brunnian.DiskProduct
