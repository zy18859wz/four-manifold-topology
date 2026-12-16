module

public import Brunnian.StandardDisk.Construction
public import Brunnian.StandardDisk.Spectrum

/-!
# Disk meridian formulas for the family in Corollary 4.5

One calculation covers the compact rounded exterior, its interior,
and the complements in both the closed and open four-ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function KnotUnits
open Appendix (E)
open StandardSphere (pad pad_disk)

variable {m : ℕ} {M : Four} {K : Tubed M} {U : Link m} {L : ℕ → Link m}

theorem Link.Exterior.subset_punctured {A : Link m} {F : Set (E 4)}
    (h : A.Exterior F) : F ⊆ A.punctured := by
  obtain ⟨u,hu,r⟩ := h
  intro x hx
  refine ⟨(r.subset hx).1,?_⟩
  rintro ⟨y,hy,ey⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  obtain ⟨w,hw,ew⟩ := (hu.center i).ge ⟨y,hi,ey⟩
  exact (r.subset hx).2 (mem_iUnion.mpr ⟨i,w,
    ⟨hw.1,by simp [Product.firstSq,hw.2.1,hw.2.2]⟩,ew⟩)

/-- One marked compact exterior and all three associated complements. -/
def Link.Formulas (A : Link m) (p : Fin m → ℕ) : Prop :=
  ∃ F, A.Exterior F ∧ SpectrumAt A F p ∧ SpectrumAt A (interior F) p ∧
    SpectrumAt A A.punctured p ∧ SpectrumAt A (A.domain : Set (E 4)) p

theorem Construction.formulas (C : Construction K U L)
    (P : SpectrumInputs) (R : Relative.AxisChoice) (W : Classifying.Whitney)
    (hm : 2 ≤ m) (n : ℕ) : (L n).Formulas (axisFamily m n) := by
  let D := C.north n
  let f := C.replacement n
  let h := f.replacement
  let a := C.chart.chart
  have ha : IsDiff a (disk 4) Relative.plus := C.chart.diff
  have e : Relative.displayed a (L n).coordinates = Relative.upper D := by
    rw [C.coordinates]
    exact funext (C.chart.cut_image D)
  obtain ⟨g,hg,_⟩ := h.replacement
  obtain ⟨N,k,hn,hi,hk,bk,ins⟩ := h.position.positive_group R hg
  have hv : Relative.DiskTubes (Relative.displayed a (L n).coordinates)
      (C.pattern.moved (C.satellite n)) := by rw [e]; exact h.coordinates
  obtain ⟨u,hu,c⟩ := recover_tubes ha hv
  have sub : pad 4 '' raw u ⊆ disk 4 := by
    rw [← pad_disk (by decide : 4 ≤ 10)]
    exact image_mono sdiff_subset
  obtain ⟨F,r,hF⟩ := recover_rounding (ha.toIsEmb.on_image sub c.raw_image)
    hu.corner_subset c.corners_image h.rounding
  have hf : (L n).Exterior F := ⟨u,hu,r⟩
  have pass {X : Set (E 4)} {Z : Four} (d : Relative.Display Z D (axisFamily m n))
      (s : X ⊆ (L n).punctured) (t : IsDiff a (pad 4 '' X) Z.pts) :
      SpectrumAt (L n) X (axisFamily m n) :=
    spectrum_of_display W d ha e ⟨u,hu⟩ hn k hk bk s t
  let Q := P.links.recognition.product
  obtain ⟨I,_,_,hI,_⟩ := Q.collar (C.exterior n)
  obtain ⟨Y,_,_,hY,_⟩ := Q.collar N
  have d := Relative.display_of_inclusion P C.companion hm (axisFamily_pos m n)
    (C.satellite n) k hk bk ins
  refine ⟨F,hf,pass f.moved.spectra.compact hf.subset_punctured hF,
    pass (f.moved.spectra.interior hI) (interior_subset.trans hf.subset_punctured) ?_,
    pass d Subset.rfl ?_,pass (d.interior P.restriction Q hY) (L n).domain_subset ?_⟩
  · rw [hI,pad_interior (by decide : 4 ≤ 10)]
    exact hF.on_inside 4
  · rw [hn,← e]
    exact (L n).punctured_chart ha
  · rw [hY,hi,(L n).domain_image,C.coordinates]
    exact C.chart.cut_complement D

end Brunnian.StandardDisk
