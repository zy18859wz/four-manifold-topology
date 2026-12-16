module

public import Brunnian.Association.Balls

/-!
# Three summands with disjoint balls in the middle one

Inside Y = Q # N the next ball is the image of a parametrized ball in Q.
Its complement in Y has two pieces, the twice-punctured Q and the punctured N.
All overlap equations use the same sphere coordinates as before.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Association
open Set Function KnotUnits

/-- The two original diagrams and the new diagram for the first two summands. -/
structure Triple (P Q N Y X Z : Four) where
  inner : SumDiagram Q.pts N.pts Y.pts
  outer : SumDiagram P.pts Y.pts X.pts
  middle : SumDiagram P.pts Q.pts Z.pts
  same : middle.leftBall = outer.leftBall
  disjoint : Disjoint (inner.leftBall '' disk 4) (middle.rightBall '' disk 4)
  parameters : EqOn (inner.left ∘ middle.rightBall) outer.rightBall (disk 4)

namespace Triple
variable {P Q N Y X Z : Four} (T : Triple P Q N Y X Z)

def center : Region := punctured (punctured Q.pts T.middle.rightBall) T.inner.leftBall
def first : Region := punctured P.pts T.outer.leftBall
def last : Region := punctured N.pts T.inner.rightBall

theorem inner_maps : MapsTo T.inner.leftBall (disk 4) (punctured Q.pts T.middle.rightBall) :=
  Basis.avoids (Basis.into_region T.inner.first) T.disjoint.symm

theorem middle_maps : MapsTo T.middle.rightBall (disk 4) (punctured Q.pts T.inner.leftBall) :=
  Basis.avoids (Basis.into_region T.middle.second) T.disjoint

theorem center_sub : T.center ⊆ punctured Q.pts T.inner.leftBall :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem middle_face {z : V} (hz : z ∈ sphere 3) : T.middle.rightBall z ∈ T.center :=
  ⟨Basis.ball_edge standard_shapes T.middle.second hz,
    (T.middle_maps (Basis.sphere_disk 3 hz)).2⟩

theorem inner_face {z : V} (hz : z ∈ sphere 3) : T.inner.leftBall z ∈ T.center :=
  ⟨T.inner_maps (Basis.sphere_disk 3 hz),
    (Basis.ball_edge standard_shapes T.inner.first hz).2⟩

theorem last_clear : Disjoint (T.outer.rightBall '' disk 4) (T.inner.right '' T.last) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have k := (T.parameters hx).trans e.symm
  obtain ⟨z,hz,h,_⟩ := (T.inner.overlap _ (T.middle_maps hx) _ hy).mp k
  exact disjoint_left.mp T.disjoint ⟨z,Basis.sphere_disk 3 hz,h⟩ ⟨x,hx,rfl⟩

theorem last_maps : MapsTo T.inner.right T.last (punctured Y.pts T.outer.rightBall) :=
  Basis.avoids T.inner.inr T.last_clear

theorem center_maps : MapsTo T.inner.left T.center (punctured Y.pts T.outer.rightBall) := by
  intro x hx
  refine ⟨T.inner.inl.maps (T.center_sub hx),?_⟩
  rintro ⟨z,hz,e⟩
  have p := T.parameters (inside_subset hz)
  have k := T.inner.inl.inj (T.middle_maps (inside_subset hz)) (T.center_sub hx) (p.trans e)
  exact hx.1.2 ⟨z,hz,k⟩

theorem partition :
    T.inner.left '' T.center ∪ T.inner.right '' T.last = punctured Y.pts T.outer.rightBall := by
  refine Subset.antisymm (union_subset T.center_maps.image_subset T.last_maps.image_subset) ?_
  intro x hx
  rcases T.inner.cover.ge hx.1 with ⟨y,hy,rfl⟩ | h
  · refine Or.inl ⟨y,⟨⟨hy.1,?_⟩,hy.2⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact hx.2 ⟨z,hz,(T.parameters (inside_subset hz)).symm⟩
  exact Or.inr h

theorem separate :
    Disjoint (T.outer.left '' T.first) ((T.outer.right ∘ T.inner.right) '' T.last) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  obtain ⟨z,hz,_,k⟩ := (T.outer.overlap _ hx _ (T.last_maps hy)).mp e.symm
  exact disjoint_left.mp T.last_clear ⟨z,Basis.sphere_disk 3 hz,k⟩ ⟨y,hy,rfl⟩

theorem cover :
    T.outer.left '' T.first ∪ (T.outer.right ∘ T.inner.left) '' T.center ∪
      (T.outer.right ∘ T.inner.right) '' T.last = X.pts := by
  rw [union_assoc,image_comp,image_comp,← image_union,T.partition]
  exact T.outer.cover

end Triple
end Brunnian.Association
