module

public import Brunnian.Units.Turn
public import Brunnian.Partner.Tubes
public import Brunnian.Partner.Layout

/-!
# Controlling a marking without changing the filled manifold

First isotope an extension over H to preserve the left solid tube. Conjugate
on the annulus by the explicit inversion from `Turn` to prescribe the *inner*
boundary map. A second tube isotopy in this annulus restores the right solid
tube, keeping both annulus boundaries fixed. Restricting to the twice-punctured
product and changing the right marking now gives the required binary gluing.
No isotopy is required to preserve a normal framing.
-/

@[expose] public section

noncomputable section

namespace Brunnian.KnotUnits

open Set Function Partner

/-- Correct a diffeomorphism relative to the whole outside boundary so that
it preserves a solid tube. The preservation of its interior and seam follow
by restriction to the image of the tube. -/
theorem preserve_tube (std : HandleFacts) (tube : TubeIsotopy)
    {H X : Four} (hH : H.pts = handle) (j : Emb H X)
    (hj : MapsTo j.f H.pts (int4 X.pts)) (bj : Bijective j.π)
    {f : V → V} (hf : IsDiff f X.pts X.pts) :
    ∃ g, IsDiff g X.pts X.pts ∧ EqOn g f (bd4 X.pts) ∧
      g '' (j.f '' int4 handle) = j.f '' int4 handle ∧
      g '' (j.f '' seam) = j.f '' seam := by
  let k := Emb.ofMap X X hf.toIsEmb
  have hkj : MapsTo (k.comp j).f H.pts (int4 X.pts) := (hf.on_inside 4).maps.comp hj
  obtain ⟨u, hu, hfix, hmove⟩ :=
    move_handle tube hH (k.comp j) j hkj hj (iso_comp k j (k.bijective hf) bj) bj
  have hg := hu.comp hf
  have him : (u ∘ f) '' (j.f '' H.pts) = j.f '' H.pts := by
    rw [image_comp, ← image_comp f j.f]
    exact hmove
  have hd := hg.toIsEmb.on_image j.emb.maps.image_subset him
  refine ⟨u ∘ f, hg, (fun _ hx => hfix ((hf.on_edge 4).maps hx)), ?_, ?_⟩
  · rw [← hH]
    have hi : j.f '' int4 H.pts = int4 (j.f '' H.pts) := j.emb.onto_image.image_inside 4
    rw [hi]
    exact hd.image_inside 4
  · rw [← std.boundary, ← hH]
    have hb : j.f '' bd4 H.pts = bd4 (j.f '' H.pts) := j.emb.onto_image.image_edge 4
    rw [hb]
    exact hd.image_edge 4

variable {δ : V → V}

theorem extend_outer (std : HandleFacts) (tube : TubeIsotopy) (lp : HandleExtension)
    (hd : IsDiff δ seam seam) :
    ∃ g, IsDiff g leftAnnulus leftAnnulus ∧ EqOn g δ seam ∧
      g '' (leftHole '' seam) = leftHole '' seam := by
  obtain ⟨H, hH⟩ := std.model
  have hL : IsEmb leftHole H.pts (int4 H.pts) := by rw [hH]; exact leftHole_emb std
  let j := Emb.ofMap H H (emb_region hL)
  obtain ⟨f, hf, hfd⟩ := lp δ hd
  have hf' : IsDiff f H.pts H.pts := by rw [hH]; exact hf
  obtain ⟨g, hg, he, hi, hb⟩ :=
    preserve_tube std tube hH j hL.maps (leftHole_iso hH j rfl) hf'
  rw [hH] at hg he
  rw [std.boundary] at he
  have sub : leftHole '' int4 handle ⊆ handle :=
    (image_mono inside_subset).trans (emb_region (leftHole_emb std)).maps.image_subset
  exact ⟨g, hg.sdiff sub hi, he.trans hfd, hb⟩

theorem extend_inner (std : HandleFacts) (tube : TubeIsotopy) (lp : HandleExtension)
    (hd : IsDiff δ (leftHole '' seam) (leftHole '' seam)) :
    ∃ g, IsDiff g leftAnnulus leftAnnulus ∧ EqOn g δ (leftHole '' seam) ∧
      g '' seam = seam := by
  obtain ⟨a, b⟩ := Turn.exchange std
  have f := Turn.diffeo std
  obtain ⟨u, hu, he, hi⟩ := extend_outer std tube lp (b.comp (hd.comp a))
  refine ⟨Turn.flip ∘ u ∘ Turn.flip, f.comp (hu.comp f), ?_, ?_⟩
  · intro x hx
    have hx' := b.maps hx
    simp only [comp_apply, he hx', Turn.flip_flip (Turn.den_pos std (Turn.inner_subset std hx)).ne',
      Turn.flip_flip (Turn.den_pos std (Turn.inner_subset std (hd.maps hx))).ne']
  · rw [image_comp, image_comp, a.image, hi, b.image]

/-- Extend an arbitrary diffeomorphism of the left attaching face over the
shell while preserving the outer and right faces setwise. -/
theorem extend_shell (std : HandleFacts) (tube : TubeIsotopy) (lp : HandleExtension)
    (ann : AnnulusFacts leftHole rightHole leftAnnulus)
    (hd : IsDiff δ (leftHole '' seam) (leftHole '' seam)) :
    ∃ g, IsDiff g pairShell pairShell ∧ EqOn g δ (leftHole '' seam) ∧
      g '' (rightHole '' seam) = rightHole '' seam ∧ g '' seam = seam := by
  obtain ⟨f, hf, hfd, hout⟩ := extend_inner std tube lp hd
  obtain ⟨H, hH⟩ := std.model
  obtain ⟨W, hW⟩ := ann.model
  have ht : IsEmb rightHole H.pts (int4 W.pts) := by rw [hH, hW]; exact ann.main
  let j := Emb.ofMap H W (emb_region ht)
  have hf' : IsDiff f W.pts W.pts := by rw [hW]; exact hf
  obtain ⟨g, hg, he, hi, hb⟩ :=
    preserve_tube std tube hH j ht.maps (ann.iso hH hW j rfl) hf'
  rw [hW] at hg he
  rw [ann.boundary] at he
  have sub : rightHole '' int4 handle ⊆ leftAnnulus :=
    (image_mono inside_subset).trans (emb_region ann.main).maps.image_subset
  rw [pairShell_left]
  exact ⟨g, hg.sdiff sub hi, (he.mono subset_union_right).trans hfd, hb,
    (image_congr (he.mono subset_union_left)).trans hout⟩

theorem right_seam_subset (std : HandleFacts) : rightHole '' seam ⊆ pairShell := by
  rw [pairShell_right]
  rintro _ ⟨x, hx, rfl⟩
  have hh : x ∈ handle := seam_subset_handle hx
  refine ⟨⟨inside_subset ((rightHole_emb std).maps hh), ?_⟩, ?_⟩
  · rintro ⟨y, hy, he⟩
    have hb : x ∈ bd4 handle := std.boundary.ge hx
    exact hb.2 (rightHole_injective he ▸ hy)
  · intro h
    exact disjoint_left.mp holes_disjoint (image_mono inside_subset h) ⟨x, hh, rfl⟩

/-- Change the first marking to the one prescribed in advance. The second
marking adjusts and both embedded fillings stay in the very same manifold. -/
theorem change_first_marking (std : HandleFacts) (tube : TubeIsotopy) (lp : HandleExtension)
    (ann : AnnulusFacts leftHole rightHole leftAnnulus)
    {A B P : Four} {μ ν μ₀ : V → V} (D : PairDiagram A B μ ν P) (hm : Marking A μ₀) :
    ∃ ν₀, Marking B ν₀ ∧ PairProduct A B μ₀ ν₀ P := by
  have hl : IsDiff leftHole seam (leftHole '' seam) :=
    (leftHole_emb std).onto_image.restrict_image seam_subset_handle
  have hr : IsDiff rightHole seam (rightHole '' seam) :=
    (rightHole_emb std).onto_image.restrict_image seam_subset_handle
  obtain ⟨a, ha, hlInv, _⟩ := (hl.comp hm).inverse_exists
  have hd := (hl.comp D.leftMark).comp ha
  obtain ⟨g, hg, hleft, hright, hout⟩ := extend_shell std tube lp ann hd
  have hgR := hg.toIsEmb.on_image (right_seam_subset std) hright
  obtain ⟨b, hb, _, hrInv⟩ := (hgR.comp hr).inverse_exists
  let ν₀ := b ∘ rightHole ∘ ν
  have hm' : Marking B ν₀ := hb.comp (hr.comp D.rightMark)
  have hsh : (D.shell ∘ g) '' pairShell = D.shell '' pairShell := by
    rw [image_comp, hg.image]
  refine ⟨ν₀, hm', ⟨{
    leftMark := hm
    rightMark := hm'
    shell := D.shell ∘ g
    first := D.first
    second := D.second
    shellEmb := D.shellEmb.comp hg.toIsEmb
    firstEmb := D.firstEmb
    secondEmb := D.secondEmb
    outer := by rw [image_comp, hout, D.outer]
    disjoint := D.disjoint
    leftFree := by rw [hsh]; exact D.leftFree
    rightFree := by rw [hsh]; exact D.rightFree
    leftSeam := ?_
    rightSeam := ?_
    cover := by rw [hsh, D.cover] }⟩⟩
  · intro x hx
    rw [D.leftSeam x hx, comp_apply, hleft (hl.maps (hm.maps hx))]
    exact congrArg (D.shell ∘ leftHole ∘ μ) (hlInv hx).symm
  · intro x hx
    rw [D.rightSeam x hx]
    exact congrArg D.shell (hrInv ((hr.comp D.rightMark).maps hx)).symm

end Brunnian.KnotUnits
