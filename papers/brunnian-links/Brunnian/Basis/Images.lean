module

public import Brunnian.Basis.Pieces

/-!
# Images of the punctured pieces after surgery

The replacement ball is disjoint from all other caps. The image of the
other punctured summand is exactly the drilled target minus the interior
of that ball. The proof uses both the overlap formula on the old side
and the actual boundary values of the surgery on the new side.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {ι : Type} {s : ℕ} {X N Y : Four} {i : ι} {A : Set ι}

theorem edge_drill {H M : Region} {u : ι → V → V} (t : Tubes H M u)
    (i : ι) {z : V} (hz : z ∈ bd4 H) : u i z ∈ drill H M u := by
  refine mem_drill.mpr ⟨t.maps i hz.1,fun j hj => ?_⟩
  by_cases h : i = j
  · subst j
    obtain ⟨x,hx,e⟩ := hj
    exact hz.2 ((t.emb i).inj (inside_subset hx) hz.1 e ▸ hx)
  · exact disjoint_left.mp (t.disjoint h) ⟨z,hz.1,rfl⟩ (image_mono inside_subset hj)

theorem away_cap {u v : ι → V → V} {p : V → V} {M R L : Region}
    (D : Shapes) (h : CircleSurgery M R u v p) (hl : L ⊆ drill handle M u)
    (i : ι) (ho : Disjoint L (u i '' handle)) : Disjoint (p '' L) (v i '' cap) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hy' : y ∈ bd4 cap :=
    ⟨hy,fun hi => (mem_drill.mp (h.outside.maps (hl hx))).2 i ⟨y,hi,he⟩⟩
  rw [D.capFace] at hy'
  have hf := edge_drill h.old i (show y ∈ bd4 handle from D.handleFace.symm ▸ hy')
  have eq := h.outside.inj hf (hl hx) ((h.seamEq i y hy').trans he)
  exact disjoint_left.mp ho hx ⟨y,seam_handle hy',eq⟩

theorem uncap {v : A → V → V} (hi : i ∈ A) (hv : Tubes cap Y.pts v) :
    drill cap Y.pts v ∪ v ⟨i,hi⟩ '' cap = drill cap Y.pts (v ∘ restIncl (i := i)) := by
  ext x
  constructor
  · rintro (h|h)
    · exact mem_drill.mpr ⟨drill_subset h,fun j => (mem_drill.mp h).2 (restIncl j)⟩
    · exact mem_drill.mpr ⟨(hv.maps _).image_subset h,fun j hj =>
        disjoint_left.mp (hv.disjoint (rest_ne hi j).symm) h (image_mono inside_subset hj)⟩
  · intro h
    by_cases hi' : x ∈ v ⟨i,hi⟩ '' cap
    · exact Or.inr hi'
    refine Or.inl (mem_drill.mpr ⟨drill_subset h, fun j hj => ?_⟩)
    rcases selected hi j with rfl | ⟨k,rfl⟩
    · exact hi' (image_mono inside_subset hj)
    · exact (mem_drill.mp h).2 k hj

theorem outside_ball {R M : Region} {C : V → V} (D : Shapes)
    (hC : IsEmb C (disk 4) M) (hcover : R ∪ C '' disk 4 = M)
    (hface : C '' sphere 3 ⊆ R) (hmeet : R ∩ C '' disk 4 ⊆ C '' sphere 3) :
    R = M \ C '' int4 (disk 4) := by
  ext x
  constructor
  · intro hx
    refine ⟨hcover ▸ show x ∈ R ∪ C '' disk 4 from Or.inl hx,?_⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := hmeet ⟨hx,⟨y,inside_subset hy,rfl⟩⟩
    have hz' : z ∈ bd4 (disk 4) := D.diskFace.symm ▸ hz
    exact hz'.2 ((hC.inj hz'.1 (inside_subset hy) e).symm ▸ hy)
  · rintro ⟨hx,ho⟩
    rw [← hcover] at hx
    rcases hx with h | ⟨z,hz,rfl⟩
    · exact h
    · have he : z ∈ bd4 (disk 4) := ⟨hz, fun h => ho ⟨z,h,rfl⟩⟩
      exact hface ⟨z,D.diskFace ▸ he,rfl⟩

namespace Position

variable {u : ι → V → V} {v : A → V → V} {p : V → V} (T : Position N X s u i)
    (hi : i ∈ A) (h : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p)

include h

theorem replacement (H : GluingInputs) :
    Nonempty (Replacement T.S.P Y T.S.D.leftBall (p ∘ T.S.D.left) (v ⟨i,hi⟩)) := by
  have hm : MapsTo T.S.D.left (strip T.S.P T.S.D.leftBall)
      (drill handle X.pts (fun j : A => u j.val)) :=
    fun z hz => T.drilled_left A ⟨z,hz,rfl⟩
  have hf := h.outside.toIsEmb.comp (T.S.D.inl.restrict T.strip_sub hm)
  refine replace H T.S.P T.d T.S.D.first T.S.leftOff (h.new.emb ⟨i,hi⟩)
    (hf.restrict Subset.rfl (fun _ hx => ⟨drill_subset (hf.maps hx),
      (mem_drill.mp (hf.maps hx)).2 ⟨i,hi⟩⟩)) ?_
  intro z hz
  exact (congrArg p (T.left (seam_handle hz))).trans
    (h.seamEq ⟨i,hi⟩ _ ((seam_map H.shapes T.d).maps hz))

variable (B : Replacement T.S.P Y T.S.D.leftBall (p ∘ T.S.D.left) (v ⟨i,hi⟩))

include B

theorem clear_caps (D : Shapes) (j : restSet A i) :
    Disjoint (B.C '' disk 4) (v (restIncl j) '' cap) := by
  rw [B.image,image_comp]
  exact disjoint_union_left.mpr ⟨away_cap D h (T.drilled_left A) (restIncl j)
    (T.left_clear j.val), h.new.disjoint (rest_ne hi j).symm⟩

theorem cover_new :
    p '' T.rightPiece A ∪ B.C '' disk 4 = drill cap Y.pts (v ∘ restIncl (i := i)) := by
  rw [B.image,image_comp,← union_assoc, union_comm (p '' T.rightPiece A),← image_union]
  change p '' (T.leftPiece ∪ T.rightPiece A) ∪ v ⟨i,hi⟩ '' cap = _
  rw [T.pieces hi,h.outside.image]
  exact uncap hi h.new

theorem overlap_new (D : Shapes) :
    p '' T.rightPiece A ∩ B.C '' disk 4 ⊆ B.C '' sphere 3 := by
  rw [B.image,image_comp]
  rintro _ ⟨⟨y,hy,rfl⟩,hnew⟩
  rcases hnew with ⟨x,hx,hxy⟩ | hcap
  · have he := h.outside.inj (T.drilled_left A hx) (T.drilled_right hi hy) hxy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    obtain ⟨z,hz,hzx,_⟩ := (T.S.D.overlap _ (T.strip_sub hx) _ (T.domain_sub A hy)).mp he
    refine ⟨z,hz,(B.boundary _ hz).trans ?_⟩
    exact congrArg p ((congrArg T.S.D.left hzx).trans he)
  · exact (disjoint_left.mp (away_cap D h (T.drilled_right hi) ⟨i,hi⟩
      (T.right_clear A)) ⟨_,hy,rfl⟩ hcap).elim

theorem remaining_outside (D : Shapes) :
    IsDiff (p ∘ T.S.D.right) (T.rightDomain A)
      (drill cap Y.pts (v ∘ restIncl (i := i)) \ B.C '' int4 (disk 4)) := by
  have hb : B.C '' disk 4 ⊆ drill cap Y.pts (v ∘ restIncl (i := i)) := by
    rw [← T.cover_new hi h B]
    exact subset_union_right
  have hm : MapsTo T.S.D.right (T.rightDomain A)
      (drill handle X.pts (fun j : A => u j.val)) :=
    fun z hz => T.drilled_right hi ⟨z,hz,rfl⟩
  apply (h.outside.toIsEmb.comp (T.S.D.inr.restrict (T.domain_sub A) hm)).on_image Subset.rfl
  rw [image_comp]
  refine outside_ball D (B.emb.restrict Subset.rfl (fun z hz => hb ⟨z,hz,rfl⟩))
    (T.cover_new hi h B) ?_ (T.overlap_new hi h B D)
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨_,⟨_,T.right_face D A hz,rfl⟩,?_⟩
  exact (congrArg p (T.identify_face D hz).symm).trans (B.boundary _ hz).symm

end Position
end Brunnian.Basis
