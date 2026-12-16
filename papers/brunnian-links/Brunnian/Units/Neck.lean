module

public import Brunnian.Units.Product
public import Brunnian.Units.Slot

/-!
# The region between the two exterior pieces

The same punctured round sphere admits a decomposition into its two
hemispheres and a decomposition into its product shell and cap. A relative
collar adjustment at the outer seam of the shell preserves both inner
markings and the entire cap.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits.Neck
open Set Function Stereo Partner

def slots : Region := plug 1 '' int4 handle ∪ plug (-1) '' int4 handle
def closedSlots : Region := plug 1 '' handle ∪ plug (-1) '' handle
def neck : Region := sphere 4 \ slots
def side (s : ℝ) : Region := neck ∩ hemi (-s)

theorem slots_subset : slots ⊆ closedSlots :=
  union_subset_union (image_mono inside_subset) (image_mono inside_subset)

theorem closed_compact (std : HandleFacts) : IsCompact closedSlots :=
  (std.compact.image_of_continuousOn
    (plug_emb std (s := 1) (by norm_num)).smooth.continuousOn).union
    (std.compact.image_of_continuousOn (plug_emb std (s := -1) (by norm_num)).smooth.continuousOn)

theorem subshell (std : HandleFacts) : closedSlots ⊆ Round.h '' int4 handle := by
  rw [closedSlots,plug,plug,slot_one,slot_neg_one,image_comp,image_comp]
  exact union_subset (image_mono (leftHole_emb std).maps.image_subset)
    (image_mono (rightHole_emb std).maps.image_subset)

theorem slots_clear (std : HandleFacts) : Disjoint closedSlots (Round.k '' cap) := by
  have hcut := (Round.cap_cut std).image
  rw [hcut]
  exact Disjoint.mono_left (subshell std) disjoint_sdiff_right

theorem cap_neck (std : HandleFacts) : Round.k '' cap ⊆ neck :=
  fun _ hx => ⟨Round.k_emb.maps.image_subset hx, fun h =>
    disjoint_left.mp (slots_clear std) (slots_subset h) hx⟩

theorem belt_neck (std : HandleFacts) : belt ⊆ neck := by
  rw [← Round.k_belt]
  exact (image_mono belt_subset_cap).trans (cap_neck std)

theorem shell_neck (r : RoundInputs) (std : HandleFacts) :
    IsDiff Round.h pairShell ((sphere 4 \ Round.k '' int4 cap) \ slots) := by
  apply (Round.handle_cut r.capFace).sdiff
  · exact union_subset ((image_mono inside_subset).trans
      (emb_region (leftHole_emb std)).maps.image_subset)
      ((image_mono inside_subset).trans (emb_region (rightHole_emb std)).maps.image_subset)
  · rw [slots,plug,plug,slot_one,slot_neg_one,image_comp,image_comp,image_union]

variable {s : ℝ} {x : V}

theorem slots_order (h : s^2 = 1) :
    slots = plug s '' int4 handle ∪ plug (-s) '' int4 handle := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · rfl
  · rw [neg_neg,union_comm]; rfl

theorem side_eq (r : RoundInputs) (h : s^2 = 1) :
    room s \ ball s '' int4 (disk 4) = side s := by
  unfold room side neck
  rw [← opposite r h, slots_order h]
  ext y
  constructor
  · rintro ⟨⟨hy,hn⟩,hm⟩
    refine ⟨⟨hy,fun hu => hu.elim hn ?_⟩,hy,hm⟩
    intro hp
    exact disjoint_left.mp (plug_disjoint (s := -s) (by rw [neg_sq,h]))
      (image_mono inside_subset hp) ((opposite r h).le ⟨hy,hm⟩)
  · rintro ⟨⟨hy,hn⟩,_,hm⟩
    exact ⟨⟨hy,fun ha => hn (Or.inl ha)⟩,hm⟩

theorem side_union : side 1 ∪ side (-1) = neck := by
  unfold side
  rw [neg_neg,← inter_union_distrib_left,union_comm,union_hemi]
  exact inter_eq_self_of_subset_left sdiff_subset

theorem side_meet : side 1 ∩ side (-1) ⊆ ball 1 '' sphere 3 := by
  rw [← equator (s := 1) (by norm_num)]
  unfold side
  rw [neg_neg]
  exact fun _ hx => ⟨hx.2.2,hx.1.2⟩

theorem seam_in_neck (std : HandleFacts) (h : s^2 = 1) (hx : x ∈ seam) :
    plug s x ∈ neck := by
  have he := plug_emb std h
  have hz := seam_subset_handle hx
  refine ⟨he.maps hz,?_⟩
  rw [slots_order h]
  rintro (⟨y,hy,eq⟩|ht)
  · exact (std.boundary.ge hx).2 (he.inj (inside_subset hy) hz eq ▸ hy)
  · exact disjoint_left.mp (plug_disjoint (s := -s) (by rw [neg_sq,h]))
      (image_mono inside_subset ht) (plug_opposite std h ⟨x,hz,rfl⟩)

theorem seam_protected (std : HandleFacts) (h : s^2 = 1) (hx : x ∈ seam) :
    plug s x ∈ (closedSlots \ slots) ∩ sphere 4 := by
  have hp := seam_in_neck std h hx
  refine ⟨⟨?_,hp.2⟩,hp.1⟩
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact Or.inl ⟨x,seam_subset_handle hx,rfl⟩
  · exact Or.inr ⟨x,seam_subset_handle hx,rfl⟩

/-- One end of the neck. The seam equation includes the precise marking
of the exterior and the precise coordinates on the shrunken handle. -/
structure EndData (s : ℝ) (A Z : Four) (μ j η : V → V) : Prop where
  mark : Marking A μ
  emb : IsEmb j A.pts Z.pts
  seamEq : ∀ x ∈ bd4 A.pts, j x = η (plug s (μ x))
  free : Disjoint (η '' neck) (j '' int4 A.pts)

variable {A B Z : Four} {μ ν : V → V} {K : Tubed Z}

theorem outside_core (K : Tubed Z) (face : bd4 cap = seam)
    {f : V → V} (e : IsEmb f A.pts (int4 K.ext.pts)) :
    Disjoint (K.tube '' cap) (f '' int4 A.pts) := by
  have h : f '' int4 A.pts ⊆ int4 K.ext.pts :=
    (image_mono inside_subset).trans e.maps.image_subset
  rw [K.interior_eq face] at h
  exact Disjoint.mono_right h disjoint_sdiff_right

theorem connect (r : RoundInputs) (std : HandleFacts) (p : RelativePaste)
    (cz : Z.Closed) (D : PairDiagram A B μ ν K.ext) (same : EqOn D.shell K.tube seam) :
    ∃ η, IsEmb η neck Z.pts ∧ EndData 1 A Z μ D.first η ∧ EndData (-1) B Z ν D.second η ∧
      η '' neck ∪ D.first '' A.pts ∪ D.second '' B.pts = Z.pts ∧ η '' belt = K.knot := by
  obtain ⟨S,hs,cs⟩ := r.sphereModel
  obtain ⟨g,hg,hl,_⟩ := (shell_neck r std).inverse_exists
  let q := D.shell ∘ g
  have es : IsEmb Round.k cap S.pts := by rw [hs]; exact Round.k_emb
  have eq : IsEmb q ((S.pts \ Round.k '' int4 cap) \ slots) K.ext.pts := by
    rw [hs]
    exact D.shellEmb.comp hg.toIsEmb
  have qe : IsEmb q ((S.pts \ Round.k '' int4 cap) \ slots) Z.pts :=
    emb_target eq K.exterior_subset
  have agree (x) (hx : x ∈ bd4 cap) : q (Round.k x) = K.tube x := by
    have h := r.capFace.le hx
    change D.shell (g (Round.k x)) = _
    rw [← Round.seam_agree h,hl (outer_subset_shell std h),same h]
  have free : Disjoint (q '' ((S.pts \ Round.k '' int4 cap) \ slots)) (K.tube '' int4 cap) := by
    have sub := eq.maps.image_subset
    rw [K.extPts] at sub
    exact Disjoint.mono_left sub disjoint_sdiff_left
  have data : PasteData S.pts Z.pts cap slots Round.k K.tube q := ⟨es,K.emb,qe,agree,free⟩
  obtain ⟨η,eη,core,fix,cover⟩ := p cs cz r.capModel r.capCompact data
    (closed_compact std) slots_subset (slots_clear std)
  rw [hs] at eη fix cover
  change η '' neck = K.tube '' cap ∪ (D.shell ∘ g) '' _ at cover
  rw [image_comp,hg.image] at cover
  have ef := emb_target (emb_region D.firstEmb) K.exterior_subset
  have eg := emb_target (emb_region D.secondEmb) K.exterior_subset
  refine ⟨η,eη,⟨D.leftMark,ef,?_,?_⟩,⟨D.rightMark,eg,?_,?_⟩,?_,?_⟩
  · intro x hx
    have h := D.leftMark.maps hx
    rw [D.leftSeam _ hx,fix (seam_protected std (s := 1) (by norm_num) h)]
    change D.shell _ = D.shell (g (Round.h (slot 1 (μ x))))
    rw [slot_one,hl (left_subset_shell std ⟨_,h,rfl⟩)]
  · rw [cover]
    exact disjoint_union_left.mpr ⟨outside_core K r.capFace D.firstEmb,D.leftFree⟩
  · intro x hx
    have h := D.rightMark.maps hx
    rw [D.rightSeam _ hx,fix (seam_protected std (s := -1) (by norm_num) h)]
    change D.shell _ = D.shell (g (Round.h (slot (-1) (ν x))))
    rw [slot_neg_one,hl (right_seam_subset std ⟨_,h,rfl⟩)]
  · rw [cover]
    exact disjoint_union_left.mpr ⟨outside_core K r.capFace D.secondEmb,D.rightFree⟩
  · rw [cover,union_assoc,union_assoc,← union_assoc (D.shell '' _),D.cover,union_comm]
    exact K.decomposition.1
  · rw [← Round.k_belt,← image_comp,image_congr (core.mono belt_subset_cap)]
    rfl

end Brunnian.KnotUnits.Neck
