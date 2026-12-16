module

public import Brunnian.Marked.Diagram

/-! # Replacing one entry of a marked product -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {A : ι → Entry} {u : ι → V → V} {X Y : Four}
    {i j : ι} {T : Entry} {r g : V → V}

namespace Diagram

variable (d : Diagram A u X)

def outside (i : ι) : Region := X.pts \ d.put i '' int4 (A i).piece.pts

theorem shell_outside (i : ι) : MapsTo d.shell (shellSet u) (d.outside i) :=
  fun _ hx => ⟨d.shellEmb.maps hx,disjoint_left.mp (d.free i) (mem_image_of_mem d.shell hx)⟩

theorem put_outside (h : j ≠ i) : MapsTo (d.put j) (A j).piece.pts (d.outside i) :=
  fun _ hx => ⟨((d.putEmb j).maps hx).1,fun a =>
    disjoint_left.mp (d.disjoint h) (mem_image_of_mem _ hx) (image_mono inside_subset a)⟩

theorem old_face (i : ι) : d.put i '' bd4 (A i).piece.pts ⊆ d.outside i := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨((d.putEmb i).maps hz.1).1,fun ⟨_,hy,hyz⟩ =>
    hz.2 ((d.putEmb i).inj hy.1 hz.1 hyz ▸ hy)⟩

/-- The new entry with its own coordinates and a diffeomorphism of the
two exteriors. All other entries still have to be transported by r. -/
structure Slot (i : ι) (T : Entry) (Y : Four) (r g : V → V) : Prop where
  new : IsEmb g T.piece.pts (int4 Y.pts)
  exterior : IsDiff r (d.outside i) (Y.pts \ g '' int4 T.piece.pts)
  outer : r '' bd4 X.pts = bd4 Y.pts
  attach : ∀ z ∈ bd4 T.piece.pts, g z = r (d.shell (u i (T.mark z)))
  images : r '' (d.put i '' bd4 (A i).piece.pts) = g '' bd4 T.piece.pts

/-- Choose the actual attaching diffeomorphism by composing the old
marking with the inverse of the new one. -/
theorem replace_one [Finite ι] (fill : FillingTheorem) (i : ι) (T : Entry) :
    ∃ Y r g, Slot d i T Y r g := by
  let a := Emb.ofMap (A i).piece X (emb_region (d.putEmb i))
  obtain ⟨l,hl,lm,_⟩ := T.marking.inverse_exists
  let μ := l ∘ (A i).mark
  have hm : IsDiff μ (bd4 (A i).piece.pts) (bd4 T.piece.pts) :=
    hl.comp (A i).marking
  obtain ⟨Y,b,r,_,h⟩ := fill a (A i).compact d.compact T.compact (d.putEmb i).maps μ hm
  refine ⟨Y,r,b.f,b.emb.restrict Subset.rfl h.interior,h.outside,h.outer,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,e⟩ := (A i).marking.onto (T.marking.maps hz)
    have ew : μ w = z := (congrArg l e).trans (lm hz)
    rw [← e,← d.join i w hw]
    exact (congrArg b.f ew.symm).trans (h.onSeam w hw).symm
  · rw [← image_comp,image_congr (show EqOn (r ∘ d.put i) (b.f ∘ μ)
      (bd4 (A i).piece.pts) from h.onSeam),image_comp,hm.image]

namespace Slot

variable {d}

theorem inner (s : Slot d i T Y r g) {x : V} (hx : x ∈ d.outside i) (hi : x ∈ int4 X.pts) :
    r x ∈ int4 Y.pts := by
  by_contra a
  obtain ⟨z,hz,e⟩ := s.outer.ge ⟨(s.exterior.maps hx).1,a⟩
  have zo : z ∈ d.outside i :=
    ⟨hz.1,fun h => hz.2 ((d.putEmb i).maps.image_subset (image_mono inside_subset h))⟩
  exact hz.2 (s.exterior.inj hx zo e.symm ▸ hi)

theorem away (s : Slot d i T Y r g) (h : j ≠ i) :
    Disjoint ((r ∘ d.put j) '' (A j).piece.pts) (g '' T.piece.pts) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have a := d.put_outside h hx
  have k : y ∈ bd4 T.piece.pts :=
    ⟨hy,fun y' => (s.exterior.maps a).2 ⟨y,y',e⟩⟩
  obtain ⟨z,hz,ez⟩ := s.images.ge ⟨y,k,e⟩
  have b := s.exterior.inj (d.old_face i hz) a ez
  exact disjoint_left.mp (d.disjoint h) (mem_image_of_mem _ hx)
    (image_mono edge_subset (b ▸ hz))

theorem move (s : Slot d i T Y r g) (h : j ≠ i) :
    IsEmb (r ∘ d.put j) (A j).piece.pts (int4 Y.pts) :=
  (s.exterior.toIsEmb.comp ((d.putEmb j).restrict Subset.rfl (d.put_outside h))).restrict
    Subset.rfl (fun _ hx => s.inner (d.put_outside h hx) ((d.putEmb j).maps hx))

theorem separate (s : Slot d i T Y r g) {P Q : Region}
    (p : P ⊆ d.outside i) (q : Q ⊆ d.outside i) (h : Disjoint P Q) :
    Disjoint (r '' P) (r '' Q) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact disjoint_left.mp h hx (s.exterior.inj (q hy) (p hx) e ▸ hy)

end Slot
end Diagram
end Brunnian.Marked
