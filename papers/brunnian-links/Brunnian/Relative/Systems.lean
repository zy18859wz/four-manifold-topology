module

public import Brunnian.Relative.Models

/-! # Boundary and doubling properties of the parallel disk model -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo

variable {ι : Type} {L Δ N : ι → Region} {D : Region} {g : V → V}

theorem curved_edge (P : DiskFacts) : edge 2 curved = curved ∩ flat := by
  have h := small_chart.image_edge 2
  rw [P.edge2] at h
  rw [← h]
  have zero {x : V} (hx : x ∈ disk 2) : ball 1 x 2 = 0 ↔ x ∈ sphere 1 := by
    have eq : r x = squareSum 0 2 x := by
      rw [r, sq4, squareSum02, hx.1 2 (by decide), hx.1 3 (by decide)]; ring
    have e : ball 1 x 2 = ht (r x) := by
      change 1 * ht (r x) = _; rw [one_mul]
    rw [e, disk_zero _ (disk2_subset hx)]
    exact ⟨fun h' => ⟨hx.1, eq.symm.trans h'.2⟩,
      fun h' => ⟨(disk2_subset hx).1, eq.trans h'.2⟩⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hd := sphere_disk_subset 1 hx
    exact ⟨small_chart.maps hd, curved_subset (small_chart.maps hd), (zero hd).mpr hx⟩
  · rintro ⟨hz, hf⟩
    obtain ⟨x, hx, rfl⟩ := small_chart.onto hz
    exact ⟨x, (zero hx).mp hf.2, rfl⟩

theorem FaceChart.diff (d : FaceChart D) : IsDiff d.map curved D :=
  d.emb.on_image Subset.rfl d.image

theorem FaceChart.subset (d : FaceChart D) : D ⊆ plus :=
  d.image.ge.trans d.emb.maps.image_subset

theorem FaceChart.edge_eq (d : FaceChart D) (P : DiskFacts) : edge 2 D = D ∩ equator := by
  rw [← d.diff.image_edge 2, curved_edge P]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨d.diff.maps hx.1, (d.proper x hx.1).mpr hx.2.2⟩
  · rintro ⟨hy, he⟩
    obtain ⟨x, hx, rfl⟩ := d.diff.onto hy
    exact ⟨x, ⟨hx, curved_subset hx, (d.proper x hx).mp he⟩, rfl⟩

theorem PositiveDisks.subset (h : PositiveDisks N) (i : ι) : N i ⊆ plus :=
  (h.chart i).some.subset

theorem PositiveDisks.compact (h : PositiveDisks N) (i : ι) : IsCompact (N i) := by
  let d := (h.chart i).some
  rw [← (d.diff.comp small_chart).image]
  exact (compact_disk 2).image_of_continuousOn (d.diff.comp small_chart).smooth.continuousOn

theorem PositiveDisks.subfamily (h : PositiveDisks N) (A : Set ι) :
    PositiveDisks (fun i : A => N i) :=
  ⟨fun i => h.chart i, fun _ _ hne => h.disjoint (Subtype.val_injective.ne hne)⟩

theorem disk_link (P : DiskFacts) (hg : IsDiff g (disk 4) plus)
    (hsub : ∀ i, L i ⊆ disk 4) (he : ∀ i, g '' L i = N i)
    (hn : PositiveDisks N) : DiskLink L := by
  have hm : g '' sphere 3 = equator := by
    rw [← P.edge4, ← boundary_plus P]
    exact hg.image_edge 4
  have hi (i : ι) := hg.toIsEmb.on_image (hsub i) (he i)
  refine ⟨hsub, ?_, ?_, ?_, g, hg, ?_⟩
  · intro i
    exact Diffeomorphic.trans ⟨_, (hn.chart i).some.diff.comp small_chart⟩
      (Diffeomorphic.symm ⟨_, hi i⟩)
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (hn.disjoint hij) ((hi i).maps hx) ((hi j).maps hy)
  · intro i
    apply (hg.inj.image_eq_image_iff (edge_subset.trans (hsub i))
      (inter_subset_left.trans (hsub i))).mp
    rw [(hi i).image_edge 2, (hn.chart i).some.edge_eq P, ← he i, ← hm]
    exact (hg.inj.image_inter (hsub i) (sphere_disk_subset 3)).symm
  · rw [show displayed g L = N from funext he]
    exact hn

theorem front_chart {t : ℝ} (h : |t| < 1) : Nonempty (FaceChart (front t)) := by
  have hb := (span_embedding h).restrict (curved_subset.trans
    (show halfBall ⊆ disk 3 from fun _ hx => hx.1))
    (show MapsTo (spanBall t) curved plus from fun x hx => (span_plus_iff h x).mpr hx.2)
  refine ⟨⟨_, hb, span_front h, ?_, width t, width_pos h, univ, isOpen_univ, subset_univ _, ?_⟩⟩
  · intro x hx
    rw [equator_iff, and_iff_right (span_sphere h x), span_on_face t hx.1]
    change width t * x 2 = 0 ↔ _
    simp [(width_pos h).ne']
  · intro x hx
    rw [span_on_face t hx.1.1]
    rfl

namespace StandardChart

variable (c : StandardChart Δ)

def double (P : DiskFacts) : DoubleChart :=
  ⟨c.chart, mirror ∘ c.chart, c.diff, mirror_diff.comp c.diff, by
    intro x hx
    have hh : c.chart x ∈ equator := by
      have he : c.chart x ∈ bd4 plus := (c.diff.on_edge 4).maps
        (by rw [show edge 4 (disk 4) = sphere 3 from P.edge4]; exact hx)
      exact (boundary_plus P).le he
    exact (mirror_fixed hh).symm⟩

theorem positive : PositiveDisks (fun i => front (c.t i)) := by
  refine ⟨fun i => front_chart (c.small i), ?_⟩
  intro i j hij
  exact disjoint_left.mpr fun _ h k => hij (c.inj (h.1.2.1.symm.trans k.1.2.1))

include c in
theorem link (P : DiskFacts) : DiskLink Δ :=
  disk_link P c.diff c.subset c.image c.positive

theorem separated : Pairwise (fun i j =>
    Disjoint (spanBall (c.t i) '' disk 3) (spanBall (c.t j) '' disk 3)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
  exact hij (c.inj (congrFun he.symm 0))

theorem unlink : Spanned (fun i => slice (c.t i)) (sphere 4) :=
  ⟨_, fun i => span_embedding (c.small i), c.separated, fun i => span_image (c.small i)⟩

theorem doubled (P : DiskFacts) :
    (c.double P).capWith Δ Δ = fun i => slice (c.t i) := by
  funext i
  change c.chart '' Δ i ∪ (mirror ∘ c.chart) '' Δ i = _
  rw [image_comp, c.image, mirror_front, slice_split]

def balls (P : DiskFacts) {X : Four} (hX : X.pts = plus) : HalfBalls ι X where
  b i := spanBall (c.t i)
  emb i := (span_embedding (c.small i)).restrict (fun _ hx => hx.1)
    (fun x hx => hX.ge ((span_plus_iff (c.small i) x).mpr hx.2))
  disjoint _ _ h := (c.separated h).mono (image_mono fun _ hx => hx.1) (image_mono fun _ hx => hx.1)
  inside i x _ hp := by
    rw [hX]
    apply plus_inside P (span_sphere (c.small i) x)
    exact mul_pos (mul_pos (width_pos (c.small i)) (amp_pos (q_nonneg x))) hp
  boundary i := by
    rw [hX, boundary_plus P]
    intro x hx
    exact equator_iff.mpr ⟨span_sphere (c.small i) x, by rw [span_height, hx.2, mul_zero]⟩

theorem ball_disks (P : DiskFacts) {X : Four} (hX : X.pts = plus) :
    (c.balls P hX).disks = fun i => front (c.t i) :=
  funext fun i => span_front (c.small i)

end StandardChart
end Brunnian.Relative

