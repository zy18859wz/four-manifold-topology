module

public import Brunnian.Surgery.Closed

/-!
# Performing disjoint framed surgeries in stages

A tube missing the first attaching region maps into the complement
of the *closed* first cap. Consequently the second exterior map is
defined on that whole cap. The two diagrams combine with exact agreement
on both sets of seams and without changing a framing.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace Stages

variable {ι : Type} {H X Y : Region} {u v : ι → V → V} {a b p : V → V}

/-- Insert one distinguished component. -/
def add (a : V → V) (u : ι → V → V) : Option ι → V → V
  | none => a
  | some i => u i

theorem tubes (ha : IsEmb a H (int4 X)) (t : Tubes H X u)
    (off : ∀ i, Disjoint (a '' H) (u i '' H)) : Tubes H X (add a u) := by
  constructor
  · rintro (_|i)
    · exact ha
    · exact t.emb i
  · rintro (_|i) (_|j) h
    · exact False.elim (h rfl)
    · exact off _
    · exact (off _).symm
    · exact t.disjoint (fun e => h (congrArg some e))

theorem drill_add (H X : Region) (a : V → V) (u : ι → V → V) :
    drill H X (add a u) = (X \ a '' int4 H) \ ⋃ i, u i '' int4 H := by
  ext z
  rw [mem_drill]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨⟨h,t none⟩,fun b => let ⟨i,k⟩ := mem_iUnion.mp b; t (some i) k⟩
  · rintro ⟨⟨h,t⟩,b⟩
    refine ⟨h,?_⟩
    rintro (_|i)
    · exact t
    · exact fun k => b (mem_iUnion.mpr ⟨i,k⟩)

theorem drill_add' (H X : Region) (a : V → V) (u : ι → V → V) :
    drill H X (add a u) = drill H X u \ a '' int4 H := by
  rw [drill_add,drill]
  ext z
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem off_drill {S : Region} (h : S ⊆ X)
    (d : ∀ i, Disjoint S (u i '' H)) : S ⊆ drill H X u :=
  fun _ hx => mem_drill.mpr ⟨h hx,fun i hi =>
    disjoint_left.mp (d i) hx (image_mono inside_subset hi)⟩

theorem avoid_new [Finite ι] (sh : Basis.Shapes) (op : CircleSurgery X Y u v p)
    {S : Region} (h : S ⊆ X) (d : ∀ i, Disjoint S (u i '' handle)) (i : ι) :
    Disjoint (p '' S) (v i '' cap) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
  have hx' := off_drill h d hx
  have rim : z ∈ bd4 cap := ⟨hz,fun w =>
    (mem_drill.mp (op.outside.maps hx')).2 i ⟨z,w,e⟩⟩
  have seam' := sh.capFace.le rim
  have eq := (op.seamEq i z seam').trans e
  have hu := op.old.face_in_drill sh.handleCpt i ⟨z,sh.handleFace.ge seam',rfl⟩
  exact disjoint_left.mp (d i) hx ⟨z,(sh.handleFace.ge seam').1,op.outside.inj hu hx' eq⟩

variable {Z : Four} {c : ι → V → V} {q : V → V}

theorem remaining (op : Surgery X Z.pts a b p) (hz : Z.Closed)
    (t : Tubes handle X (add a u)) :
    Tubes handle Z.pts (fun i => p ∘ u i) := by
  have sub (i : ι) : MapsTo (u i) handle (X \ a '' int4 handle) := by
    intro z hz
    exact ⟨t.maps (some i) hz,fun k =>
      disjoint_left.mp (t.disjoint (show some i ≠ none from by simp)) ⟨z,hz,rfl⟩
        (image_mono inside_subset k)⟩
  constructor
  · intro i
    rw [show int4 Z.pts = Z.pts from Body.int_eq_of_closed hz]
    exact (op.outside.toIsEmb.restrict Subset.rfl (fun _ h => (op.outside.maps h).1)).comp
      ((t.emb (some i)).restrict Subset.rfl (sub i))
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact disjoint_left.mp (t.disjoint (show some i ≠ some j from by simpa))
      ⟨x,hx,rfl⟩ ⟨y,hy,op.outside.inj (sub j hy) (sub i hx) h⟩

theorem combine [Finite ι] (sh : Basis.Shapes) (hz : Z.Closed)
    (t : Tubes handle X (add a u)) (f : Surgery X Y a b p)
    (g : CircleSurgery Y Z.pts (fun i => p ∘ u i) c q) :
    CircleSurgery X Z.pts (add a u) (add (q ∘ b) c) (q ∘ p) := by
  have dis (i : ι) : Disjoint (u i '' handle) (a '' handle) :=
    t.disjoint (show some i ≠ none from by simp)
  have miss (i : ι) : Disjoint (b '' cap) ((p ∘ u i) '' handle) := by
    rw [image_comp]
    exact (avoid_new sh f (t.maps (some i)).image_subset (fun _ => dis i) ()).symm
  have sub : b '' cap ⊆ drill handle Y (fun i => p ∘ u i) :=
    off_drill (f.beltTube.maps.image_subset.trans inside_subset) miss
  have new : IsEmb (q ∘ b) cap (int4 Z.pts) := by
    rw [show int4 Z.pts = Z.pts from Body.int_eq_of_closed hz]
    exact (g.outside.toIsEmb.restrict Subset.rfl (fun _ h => drill_subset (g.outside.maps h))).comp
      (f.beltTube.restrict Subset.rfl (mapsTo_iff_image_subset.mpr sub))
  refine ⟨t,tubes new g.new (fun i => ?_),?_,?_⟩
  · rw [image_comp]
    exact avoid_new sh g (f.beltTube.maps.image_subset.trans inside_subset) miss i
  · have sub_old : (⋃ i, u i '' int4 handle) ⊆ X \ a '' int4 handle := by
      apply iUnion_subset
      intro i z h
      exact ⟨(t.maps (some i)).image_subset (image_mono inside_subset h),
        fun k => disjoint_left.mp (dis i) (image_mono inside_subset h) (image_mono inside_subset k)⟩
    have s := f.outside.sdiff sub_old rfl
    rw [image_iUnion] at s
    simp only [← image_comp] at s
    have sub' : b '' int4 cap ⊆ drill handle Y (fun i => p ∘ u i) :=
      (image_mono inside_subset).trans sub
    have r := g.outside.sdiff sub' (image_comp q b _).symm
    rw [drill_add,drill_add']
    refine r.comp ?_
    convert s using 1
    unfold drill
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  · rintro (_|i) z hz'
    · exact congrArg q (f.seamEq () z hz')
    · exact g.seamEq i z hz'

end Stages
end Brunnian
