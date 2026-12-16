module

public import Brunnian.Bing.Meridians
public import Brunnian.Bing.Transverse
public import Brunnian.Links.Recognition

/-!
# The dual basis theorem for an arbitrary finite system of balls

Only the cut-region and bicollar hypotheses are needed in addition to
the previously established theorem on the free meridian group of the
unlink. The basis, the meridian identifications and the calculation
of a single crossing are all derived here.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function

theorem dual_meridians (C : CutInputs) (P : RecognitionInputs) : DualMeridians := by
  intro ι _ L b F hb hd he hn
  have un : Spanned L.L (sphere 4) := ⟨b,hb,hd,he⟩
  obtain ⟨m,hm⟩ := L.open_basis P.link P.shapes.capFace (L.standard P un).2
  let B := fun i => b i '' disk 3
  have ho : L.O.pts = sphere 4 \ ⋃ i, b i '' sphere 2 := by
    rw [L.open_eq]
    exact congrArg (fun A : Region => sphere 4 \ A) (iUnion_congr (fun i => (he i).symm))
  have closed (i : ι) : IsClosed (B i) :=
    ((compact_disk 3).image_of_continuousOn (hb i).smooth.continuousOn).isClosed
  have sub (i : ι) : L.L i ⊆ B i := by
    rw [← he]
    exact image_mono (sphere_disk_subset 2)
  have simple := C.simple L.O b ho hb hd
  obtain ⟨N,H⟩ := C.tubular L.O b F ho hb hd hn
  obtain ⟨δ,g,read⟩ := (H.cover simple closed).choose_basings
  obtain ⟨e,eg⟩ := read.basis m
  refine ⟨e,δ,?_,?_⟩
  · intro i
    rw [eg]
    exact H.dual_meridian simple closed read P.shapes hd sub m hm i
  · intro γ i a c t s h
    rw [H.single_pass simple closed read h]
    split <;> simp only [map_inv,eg]

end Brunnian.Bing
