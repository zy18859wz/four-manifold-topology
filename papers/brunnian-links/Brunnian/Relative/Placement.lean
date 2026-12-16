module

public import Brunnian.Relative.Axis
public import Brunnian.Relative.Compare

/-!
# Smooth maps on the retained part of the upper hemisphere

Identity near the equator is used both to certify neatness of the new
disks and to compare the two systems of half-ball coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function

/-- The map is defined on a specified subset of the hemisphere. -/
structure Placement (Q : Region) (f : V → V) : Prop where
  emb : IsEmb f Q plus
  face : ∀ x ∈ Q, f x ∈ equator ↔ x ∈ equator
  near : ∃ W : Region, IsOpen W ∧ equator ⊆ W ∧ EqOn f id (Q ∩ W)

variable {Q C : Region} {f g : V → V} {ι : Type} {L : ι → Region}

namespace Placement

variable (p : Placement Q f)
include p

theorem precompose (hg : IsDiff g plus plus) (hc : IsCompact C)
    (away : Disjoint C equator) (fix : EqOn g id (plus \ C)) :
    Placement (plus ∩ g ⁻¹' Q) (f ∘ g) := by
  have hf : EqOn g id equator := fun _ hx =>
    fix ⟨hx.1, disjoint_left.mp away.symm hx⟩
  obtain ⟨W,ho,hs,he⟩ := p.near
  refine ⟨p.emb.comp (hg.toIsEmb.restrict inter_subset_left (fun _ hx => hx.2)), ?_,
    W \ C, ho.sdiff hc.isClosed, fun _ hx => ⟨hs hx, disjoint_left.mp away.symm hx⟩, ?_⟩
  · intro x hx
    rw [comp_apply, p.face _ hx.2]
    constructor
    · intro h
      have e : g (g x) = g x := hf h
      exact hg.inj (hg.maps hx.1) hx.1 e ▸ h
    · intro h
      rwa [hf h]
  · rintro x ⟨⟨hx,hgx⟩,hw,hc'⟩
    have h : g x = x := fix ⟨hx,hc'⟩
    rw [comp_apply,he (show g x ∈ Q ∩ W from ⟨hgx,by rw [h]; exact hw⟩),id_eq,h,id_eq]

theorem chart {D : Region} (d : FaceChart D) (hs : D ⊆ Q) :
    Nonempty (FaceChart (f '' D)) := by
  have hd := d.emb.restrict Subset.rfl (show MapsTo d.map curved Q from
    fun _ hx => hs (d.diff.maps hx))
  refine ⟨⟨f ∘ d.map, p.emb.comp hd, by rw [image_comp, d.image], ?_, ?_⟩⟩
  · intro x hx
    exact (p.face _ (hd.maps hx)).trans (d.proper x hx)
  · obtain ⟨c,hc,U,hu,hsub,hheight⟩ := d.height
    obtain ⟨W,hw,hwsub,hfix⟩ := p.near
    obtain ⟨O,ho,hpre⟩ := continuousOn_iff'.mp d.emb.smooth.continuousOn W hw
    refine ⟨c,hc,U ∩ O,hu.inter ho,?_,?_⟩
    · intro x hx
      have h : d.map x ∈ W := hwsub ((d.proper x hx.1).mpr hx.2.2)
      exact ⟨hsub hx,(hpre.le ⟨h,hx.1⟩).1⟩
    · rintro x ⟨hx,hxu,hxo⟩
      have h : d.map x ∈ W := (hpre.ge ⟨hxo,hx⟩).1
      rw [comp_apply, hfix (show d.map x ∈ Q ∩ W from ⟨hd.maps hx,h⟩),id_eq]
      exact hheight x ⟨hx,hxu⟩

theorem disks (d : PositiveDisks L) (hs : ∀ i, L i ⊆ Q) :
    PositiveDisks (displayed f L) := by
  refine ⟨fun i => p.chart (d.chart i).some (hs i), ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact disjoint_left.mp (d.disjoint hij) hx (p.emb.inj (hs j hy) (hs i hx) he ▸ hy)

variable {X : Four} (P : DiskFacts) (hX : X.pts = plus)
    (B : HalfBalls ι X) (hs : ∀ i, B.b i '' halfBall ⊆ Q)

def balls (p : Placement Q f) (P : DiskFacts) (hX : X.pts = plus) (B : HalfBalls ι X)
    (hs : ∀ i, B.b i '' halfBall ⊆ Q) : HalfBalls ι X where
  b i := f ∘ B.b i
  emb i := Partner.emb_target
    (p.emb.comp ((B.emb i).restrict Subset.rfl (mapsTo_iff_image_subset.mpr (hs i)))) hX.ge
  disjoint i j hij := by
    simp only [image_comp,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (B.disjoint hij) hx (p.emb.inj (hs j hy) (hs i hx) he ▸ hy)
  inside i x hx hp := by
    have h := hs i (mem_image_of_mem (B.b i) hx)
    have hb : bd4 X.pts = equator := by rw [hX,boundary_plus P]
    by_contra hn
    have he := hb.le (show f (B.b i x) ∈ bd4 X.pts from ⟨hX.ge (p.emb.maps h),hn⟩)
    exact (hb.ge ((p.face _ h).mp he)).2 (B.inside i x hx hp)
  boundary i := by
    have hb : bd4 X.pts = equator := by rw [hX,boundary_plus P]
    exact fun _ hx => hb.ge ((p.face _ (hs i (mem_image_of_mem (B.b i) hx.1))).mpr
      (hb.le (B.boundary i hx)))

include P hX hs in
theorem slide [Finite ι] (ext : FaceExtension) :
    Isotopic true X.pts (bd4 X.pts) B.disks (displayed f B.disks) := by
  have hb : bd4 X.pts = equator := by rw [hX,boundary_plus P]
  have eq : displayed f B.disks = (p.balls P hX B hs).disks := by
    funext i
    change f '' (B.b i '' curved) = (f ∘ B.b i) '' curved
    rw [image_comp]
  rw [eq]
  apply HalfBalls.compare ext
  intro i
  obtain ⟨W,hw,he,hfix⟩ := p.near
  obtain ⟨U,hu,hpre⟩ := continuousOn_iff'.mp (B.emb i).smooth.continuousOn W hw
  refine ⟨U,hu,?_,?_⟩
  · intro x hx
    exact (hpre.le ⟨he (hb.le (B.boundary i hx)),hx.1⟩).1
  · intro x hx
    have h : B.b i x ∈ W := (hpre.ge ⟨hx.2,hx.1⟩).1
    exact (hfix ⟨hs i (mem_image_of_mem (B.b i) hx.1),h⟩).symm

end Placement

end Brunnian.Relative

