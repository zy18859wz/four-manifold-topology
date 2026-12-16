module

public import Brunnian.Partner.Layout

/-!
# Gluing embeddings across a compact common face

We invoke the relative uniqueness of smoothing along one seam. The assembly
of a pair uses it twice, on explicitly identified complements. In particular,
there is no input asserting that a marked binary product embeds in a target.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- Relative smooth gluing along the full boundary of a compact piece.
The embeddings agree on that boundary and occupy disjoint sides. The
outside map may change on a thin collar, keeping its image and its values
on the other boundary components. See Hirsch, chapter 8 §§1-2. -/
def SmoothGluing : Prop :=
  ∀ {D X Y : Four} (i : Emb D X), D.Compact → X.Compact →
    MapsTo i.f D.pts (int4 X.pts) → ∀ j w,
    IsEmb j D.pts (int4 Y.pts) → IsEmb w (X.pts \ i.f '' int4 D.pts) Y.pts →
    Disjoint (w '' (X.pts \ i.f '' int4 D.pts)) (j '' int4 D.pts) →
    (∀ x ∈ bd4 D.pts, w (i.f x) = j x) →
    ∃ F, IsEmb F X.pts Y.pts ∧ EqOn (F ∘ i.f) j D.pts ∧ EqOn F w (bd4 X.pts) ∧
      F '' (X.pts \ i.f '' int4 D.pts) = w '' (X.pts \ i.f '' int4 D.pts)

namespace Partner

variable {A B D X Y : Four} {μ ν k b w : V → V}

theorem apply_gluing (glue : SmoothGluing) (i : Emb D X) (cd : D.Compact) (cx : X.Compact)
    (hi : MapsTo i.f D.pts (int4 X.pts))
    (hk : IsEmb k D.pts (int4 Y.pts)) (hw : IsEmb w (X.pts \ i.f '' int4 D.pts) Y.pts)
    (dis : Disjoint (w '' (X.pts \ i.f '' int4 D.pts)) (k '' int4 D.pts))
    (joinEq : ∀ x ∈ bd4 D.pts, w (i.f x) = k x) :
    ∃ F, IsEmb F X.pts Y.pts ∧ EqOn (F ∘ i.f) k D.pts ∧ EqOn F w (bd4 X.pts) ∧
      F '' X.pts = w '' (X.pts \ i.f '' int4 D.pts) ∪ k '' D.pts := by
  obtain ⟨F, hF, inner, outer, left⟩ := glue i cd cx hi k w hk hw dis joinEq
  refine ⟨F, hF, inner, outer, ?_⟩
  rw [← left, ← image_congr inner, image_comp, ← image_union]
  apply congrArg (Set.image F)
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ i.f '' int4 D.pts
    · exact Or.inr (image_mono inside_subset h)
    · exact Or.inl ⟨hx, h⟩
  · rintro (h | h)
    · exact h.1
    · exact i.emb.maps.image_subset h

theorem seam_sub : seam ⊆ handle := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

theorem seam_outside (std : HandleFacts) {t : V → V}
    (ht : IsEmb t handle (int4 handle)) : seam ⊆ handle \ t '' int4 handle := by
  intro x hx
  exact ⟨seam_sub hx, fun ⟨_, hy, eq⟩ => (std.boundary.ge hx).2
    (eq ▸ ht.maps (inside_subset hy))⟩

theorem seam_pair (std : HandleFacts) : seam ⊆ pairShell := by
  intro x hx
  exact ⟨seam_sub hx, fun h => h.elim (seam_outside std (leftHole_emb std) hx).2
    (seam_outside std (rightHole_emb std) hx).2⟩

theorem left_pair (std : HandleFacts) : MapsTo leftHole seam pairShell := by
  intro x hx
  have he := seam_sub hx
  refine ⟨inside_subset ((leftHole_emb std).maps he), ?_⟩
  rintro (⟨y, hy, eq⟩ | h)
  · exact (std.boundary.ge hx).2 (leftHole_injective eq ▸ hy)
  · exact disjoint_left.mp holes_disjoint ⟨x, he, rfl⟩ (image_mono inside_subset h)

theorem right_pair (std : HandleFacts) : MapsTo rightHole seam pairShell := by
  intro x hx
  have he := seam_sub hx
  refine ⟨inside_subset ((rightHole_emb std).maps he), ?_⟩
  rintro (h | ⟨y, hy, eq⟩)
  · exact disjoint_left.mp holes_disjoint (image_mono inside_subset h) ⟨x, he, rfl⟩
  · exact (std.boundary.ge hx).2 (rightHole_injective eq ▸ hy)

theorem shell_complement (std : HandleFacts) (d : PairDiagram A B μ ν X) :
    (X.pts \ d.first '' int4 A.pts) \ d.second '' int4 B.pts = d.shell '' pairShell := by
  ext z
  constructor
  · rintro ⟨⟨hz, hn⟩, hn'⟩
    rcases d.cover.ge hz with (h | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
    · exact h
    · have hb : x ∈ bd4 A.pts := ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩
      exact ⟨_, left_pair std (d.leftMark.maps hb), (d.leftSeam x hb).symm⟩
    · have hb : y ∈ bd4 B.pts := ⟨hy, fun h => hn' ⟨y, h, rfl⟩⟩
      exact ⟨_, right_pair std (d.rightMark.maps hb), (d.rightSeam y hb).symm⟩
  · intro h
    exact ⟨⟨d.shellEmb.maps.image_subset h, disjoint_left.mp d.leftFree h⟩,
      disjoint_left.mp d.rightFree h⟩

/-- Placement of the three pieces with their actual seam equations. -/
structure Placement (A B Y : Four) (μ ν k b w : V → V) : Prop where
  first : IsEmb k A.pts (int4 Y.pts)
  second : IsEmb b B.pts (int4 Y.pts)
  shell : IsEmb w pairShell (int4 Y.pts)
  disjoint : Disjoint (k '' A.pts) (b '' B.pts)
  leftFree : Disjoint (w '' pairShell) (k '' int4 A.pts)
  rightFree : Disjoint (w '' pairShell) (b '' int4 B.pts)
  leftSeam : ∀ x ∈ bd4 A.pts, k x = w (leftHole (μ x))
  rightSeam : ∀ x ∈ bd4 B.pts, b x = w (rightHole (ν x))

/-- Embed the binary pair without changing the specified map of the first
summand. Equality on this summand is important for both the compact set
and the fundamental group calculation. -/
theorem embed_pair (std : HandleFacts) (io : OpenInteriors) (exc : ExcisionInputs)
    (glue : SmoothGluing) (ca : A.Compact) (cb : B.Compact) (cx : X.Compact)
    (ba : BoundaryIso A) (d : PairDiagram A B μ ν X) (p : Placement A B Y μ ν k b w) :
    ∃ F : Emb X Y, MapsTo F.f X.pts (int4 Y.pts) ∧ EqOn (F.f ∘ d.first) k A.pts := by
  let i := Emb.ofMap A X (emb_region d.firstEmb)
  have hi : MapsTo i.f A.pts (int4 X.pts) := d.firstEmb.maps
  obtain ⟨W, _, hW, _, _, hin⟩ := exterior_iso exc i ca ba hi
  have cw : W.Compact := by unfold Body.Compact; rw [hW]; exact outside_compact io i cx
  have sec : IsEmb d.second B.pts (int4 W.pts) := by
    rw [outside_inside i ca hW hin]
    apply d.secondEmb.restrict Subset.rfl
    intro x hx
    exact ⟨d.secondEmb.maps hx, disjoint_left.mp d.disjoint.symm ⟨x, hx, rfl⟩⟩
  let j := Emb.ofMap B W (emb_region sec)
  have he : W.pts \ j.f '' int4 B.pts = d.shell '' pairShell := by
    rw [hW]
    exact shell_complement std d
  obtain ⟨q, hq, hleft, _⟩ := d.shellEmb.onto_image.inverse_exists
  have ho : IsEmb (w ∘ q) (W.pts \ j.f '' int4 B.pts) Y.pts := by
    rw [he]; exact emb_region (p.shell.comp hq.toIsEmb)
  have hwi : (w ∘ q) '' (W.pts \ j.f '' int4 B.pts) = w '' pairShell := by
    rw [he, image_comp, hq.image]
  have hd : Disjoint ((w ∘ q) '' (W.pts \ j.f '' int4 B.pts)) (b '' int4 B.pts) := by
    rw [hwi]; exact p.rightFree
  have hs : ∀ x ∈ bd4 B.pts, (w ∘ q) (j.f x) = b x := by
    intro x hx
    change w (q (d.second x)) = b x
    rw [d.rightSeam x hx, hleft (right_pair std (d.rightMark.maps hx)), p.rightSeam x hx]
  obtain ⟨f, hf, _, hfout, him⟩ := apply_gluing glue j cb cw sec.maps p.second ho hd hs
  rw [hwi] at him
  have hf' : IsEmb f (X.pts \ i.f '' int4 A.pts) Y.pts := by rw [← hW]; exact hf
  have hd' : Disjoint (f '' (X.pts \ i.f '' int4 A.pts)) (k '' int4 A.pts) := by
    rw [← hW, him, disjoint_union_left]
    exact ⟨p.leftFree, p.disjoint.symm.mono_right (image_mono inside_subset)⟩
  have hs' : ∀ x ∈ bd4 A.pts, f (i.f x) = k x := by
    intro x hx
    have hm : i.f x ∈ bd4 W.pts := by
      rw [outside_boundary i hi ca hW hin]; exact Or.inr ⟨x, hx, rfl⟩
    rw [hfout hm]
    change w (q (d.first x)) = k x
    rw [d.leftSeam x hx, hleft (left_pair std (d.leftMark.maps hx)), p.leftSeam x hx]
  obtain ⟨F, hF, hinner, _, him'⟩ := apply_gluing glue i ca cx hi p.first hf' hd' hs'
  refine ⟨Emb.ofMap X Y hF, mapsTo_iff_image_subset.mpr ?_, hinner⟩
  change F '' X.pts ⊆ _
  rw [him', ← hW, him]
  exact union_subset (union_subset p.shell.maps.image_subset p.second.maps.image_subset)
    p.first.maps.image_subset

end Partner
end Brunnian

