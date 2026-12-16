module

public import Brunnian.Disk.Manifold

/-!
# Compact disk exteriors with rounded corners

Both comparison results apply to arbitrary disjoint, proper smooth
product tubes. No collar, isotopy or rounding theorem is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function Fibers Branched ContinuousMap Tube

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V} {C : Region} {R : ℝ}

namespace Tube

theorem protect (h : DiskTubes L u) (hr : 0 < R) (ht : R < 1)
    (c : IsCompact C) (sub : C ⊆ int4 (installed u (sharp R))) :
    ∃ q : Bend R, EqOn (act u q.round) _root_.id C := by
  let K := ⋃ i, (u i ⁻¹' C) ∩ block
  have k : IsCompact K := by
    apply isCompact_iUnion
    intro i
    obtain ⟨U,hu,e⟩ := continuousOn_iff_isClosed.mp
      (h.emb i).smooth.continuousOn C c.isClosed
    rw [e]
    exact compact_block.inter_left hu
  have g : K ⊆ aperture R := by
    intro z hz
    obtain ⟨i,m,a⟩ := mem_iUnion.mp hz
    have b := sub m
    rw [← sharp_inside h hr] at b
    exact (at_installed h (open_sub _) i a).mp (inside_subset b)
  have sep : ∃ d, 0 < d ∧ R+d < 1 ∧ ∀ z ∈ K, R+d ≤ fstSq z := by
    by_cases b : K.Nonempty
    · obtain ⟨y,hy,m⟩ := k.exists_isMinOn b first_sm.continuous.continuousOn
      have p := (g hy).2
      have y1 := (block_iff.mp (g hy).1).2.1
      exact ⟨(fstSq y-R)/2,by linarith,by linarith,fun _ a =>
        le_trans (by linarith : R + (fstSq y-R)/2 ≤ fstSq y) (m a)⟩
    exact ⟨(1-R)/2,by linarith,by linarith,fun _ a => (b ⟨_,a⟩).elim⟩
  obtain ⟨d,p,e,m⟩ := sep
  obtain ⟨q,b⟩ := Bend.exists_small hr p e
  refine ⟨q,fun x hx => ?_⟩
  rcases installed_cases (inside_subset (sub hx)) with o|⟨i,z,hz,rfl⟩
  · exact off _ o.2
  have a := m z (mem_iUnion.mpr ⟨i,hx,hz.1⟩)
  rw [← b] at a
  rw [at_tube h i q.round hz.1,q.round_eq hz (q.above hz a),id_eq]

end Tube

/-- In addition to the prescribed smooth comparison and homotopy
equivalence, the rounding map itself fixes the protected compact set. -/
theorem DiskTubes.rounding (h : DiskTubes L u)
    (c : IsCompact C) (sub : C ⊆ int4 (raw u)) :
    ∃ (Z : Four) (g : V → V), Z.Compact ∧ Z.pts ⊆ raw u ∧
      TopIso g (raw u) Z.pts ∧ IsDiff g (int4 (raw u)) (int4 Z.pts) ∧
      IsDiff g (raw u \ corners u) (Z.pts \ g '' corners u) ∧
      EqOn g _root_.id C ∧
      ∃ e : Z.pts ≃ₕ ↥(raw u), ∀ x, (e x).val = x.val := by
  obtain ⟨w,a,d,p,t,e⟩ := h.enlarge
  have m := h.compact_raw
  rw [raw_eq d p t.le e] at m sub ⊢
  rw [corners_eq p t.le e]
  obtain ⟨q,fixed⟩ := protect d (by positivity) (by nlinarith) c sub
  obtain ⟨B,hB⟩ := q.body d
  have compact : B.Compact := by
    change IsCompact B.pts
    rw [hB,← (q.installed_top d).image]
    exact m.image_of_continuousOn (q.installed_top d).continuous
  refine ⟨B,act w q.round,compact,?_⟩
  rw [hB]
  exact ⟨installed_mono _ q.rounded_sharp,q.installed_top d,q.installed_inside d,
    q.installed_off d,fixed,q.inclusion d⟩

theorem standard_corner_rounding : CornerRounding := by
  intro ι inst L u h C c sub
  obtain ⟨Z,g,m,z,b,d,a,f,e⟩ := h.rounding c sub
  refine ⟨Z,⟨m,z,g,b,d,a⟩,fun x hx => ?_,e⟩
  exact (show g x = x from f hx) ▸ d.maps (sub hx)

end Brunnian.Relative
