module

public import Brunnian.Units.Room

/-!
# Punctured summands of a connected sum

Each half of the neck is attached to its exterior using the given
boundary marking. We compare it to the punctured ambient manifold.
Straightening takes place at the exterior seam and leaves both the
joining three-sphere and the knot disk untouched.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits.Neck
open Set Function Stereo Partner

variable {A X Z : Four} {s : ℝ} {K : Tubed X} {a b d j μ η u : V → V}

theorem sphere_in_outside (r : RoundInputs) (hb : IsEmb b (disk 4) X.pts)
    {x : V} (hx : x ∈ sphere 3) : b x ∈ X.pts \ b '' int4 (disk 4) := by
  have e := r.ballFace.ge hx
  refine ⟨hb.maps e.1,?_⟩
  rintro ⟨y,hy,h⟩
  exact e.2 (hb.inj (inside_subset hy) e.1 h ▸ hy)

/-- One punctured summand, with its outside, knot disk and gluing sphere
all identified in the target. -/
structure SideData (s : ℝ) (K : Tubed X) (A Z : Four) (j η b d : V → V) : Prop where
  cut : FixedBall s K b
  ballEmb : IsEmb b (disk 4) (int4 X.pts)
  emb : IsEmb d (X.pts \ b '' int4 (disk 4)) Z.pts
  region : d '' (X.pts \ b '' int4 (disk 4)) = j '' A.pts ∪ η '' side s
  core : d '' (K.knot \ b '' int4 (disk 4)) = η '' (belt ∩ side s)
  boundary : ∀ x ∈ sphere 3, d (b x) = η (ball s x)

theorem attach_side (r : RoundInputs) (p : RelativePaste) (cx : X.Closed) (cz : Z.Closed)
    (ca : A.Compact) (h : s^2 = 1) (c : Placed s K a u b)
    (C : Capping A μ K) (eη : IsEmb η neck Z.pts) (E : EndData s A Z μ j η) :
    ∃ d, SideData s K A Z j η b d := by
  let T := K.knot ∪ b '' disk 4
  let R := b '' int4 (disk 4)
  have ct : IsCompact T :=
    (r.belt_compact.image_of_continuousOn
      (K.emb.smooth.continuousOn.mono belt_subset_cap)).union
      (r.ballCompact.image_of_continuousOn c.emb.smooth.continuousOn)
  have rt : R ⊆ T := (image_mono inside_subset).trans subset_union_right
  have cuts := c.protected_part r h C
  have cj : IsEmb C.j A.pts X.pts := emb_target C.diff.toIsEmb K.exterior_subset
  have hb := emb_target c.emb K.emb.maps.image_subset
  have hb' : IsEmb b (disk 4) (int4 X.pts) := by
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed cx]
    exact hb
  have sideEmb : IsEmb (η ∘ u) ((X.pts \ C.j '' int4 A.pts) \ R) Z.pts := by
    rw [tube_outside r C]
    exact eη.comp (emb_target (c.side_diff r h).toIsEmb inter_subset_left)
  have other : (η ∘ u) '' ((X.pts \ C.j '' int4 A.pts) \ R) = η '' side s := by
    unfold R
    rw [tube_outside r C,image_comp,(c.side_diff r h).image]
  have agree (x) (hx : x ∈ bd4 A.pts) : (η ∘ u) (C.j x) = j x := by
    rw [comp_apply,c.seam C E.mark x hx,E.seamEq _ hx]
  have free : Disjoint ((η ∘ u) '' ((X.pts \ C.j '' int4 A.pts) \ R)) (j '' int4 A.pts) := by
    rw [other]
    exact Disjoint.mono_left (image_mono inter_subset_left) E.free
  have data : PasteData X.pts Z.pts A.pts R C.j j (η ∘ u) :=
    ⟨cj,E.emb,sideEmb,agree,free⟩
  obtain ⟨d,ed,_,fix,cover⟩ := p cx cz A.manifold ca data ct rt cuts
  rw [other] at cover
  refine ⟨d,c.fixed_ball h,hb',ed,cover,?_,?_⟩
  · have coreSub : K.knot \ R ⊆ (T \ R) ∩ X.pts :=
      fun _ hx => ⟨⟨Or.inl hx.1,hx.2⟩,K.knot_subset hx.1⟩
    change d '' (K.knot \ R) = _
    rw [image_congr (fix.mono coreSub),image_comp]
    exact congrArg (Set.image η) (c.knot_side r h)
  · intro x hx
    have hh := sphere_in_outside r hb hx
    have he : b x ∈ (T \ R) ∩ X.pts := ⟨⟨Or.inr ⟨x,(r.ballFace.ge hx).1,rfl⟩,hh.2⟩,hh.1⟩
    exact (fix he).trans (congrArg η (c.atBall (r.ballFace.ge hx).1))

theorem make_side (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion)
    (p : RelativePaste) (cx : X.Closed) (cz : Z.Closed) (ca : A.Compact) (h : s^2 = 1)
    (C : Capping A μ K) (eη : IsEmb η neck Z.pts) (E : EndData s A Z μ j η) :
    ∃ b d, SideData s K A Z j η b d := by
  obtain ⟨_,ha⟩ := adapted r std m h
  obtain ⟨_,b,hb⟩ := place K h ha
  exact ⟨b,attach_side r p cx cz ca h hb C eη E⟩

theorem no_crossing (std : HandleFacts) (h : s^2 = 1)
    (eη : IsEmb η neck Z.pts) (E : EndData s A Z μ j η) :
    Disjoint (j '' A.pts) (η '' side (-s)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hb : x ∈ bd4 A.pts := ⟨hx,fun hi =>
    disjoint_left.mp E.free ⟨y,hy.1,he⟩ ⟨x,hi,rfl⟩⟩
  have hm := E.mark.maps hb
  have e := eη.inj hy.1 (seam_in_neck std h hm) (he.trans (E.seamEq _ hb))
  have hs := hy.2
  rw [neg_neg,e] at hs
  exact disjoint_left.mp (plug_disjoint h) ⟨_,seam_subset_handle hm,rfl⟩ hs

end Brunnian.KnotUnits.Neck
