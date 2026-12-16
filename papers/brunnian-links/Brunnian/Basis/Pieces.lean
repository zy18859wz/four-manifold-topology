module

public import Brunnian.Basis.ProductBall

/-!
# The two pieces of a drilled connected sum

The common face is parametrized by the same S³ on the two sides. We
compute the complement of the chosen subfamily and its face literally as
subsets, retaining the charts on every surviving tube.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {ι : Type} {s : ℕ} {X N : Four} {i : ι} {u : ι → V → V} {A : Set ι}

/-- Selected labels in the complementary family. -/
def restSet (A : Set ι) (i : ι) : Set {j // j ≠ i} := {j | j.val ∈ A}

def restIncl : restSet A i → A := fun j => ⟨j.val.val,j.property⟩

theorem rest_injective : Injective (restIncl (A := A) (i := i)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun j : A => j.val) h))

theorem rest_ne (hi : i ∈ A) (j : restSet A i) : restIncl j ≠ (⟨i,hi⟩ : A) :=
  fun h => j.val.property (congrArg Subtype.val h)

theorem card_restSet [Finite ι] (hi : i ∈ A) :
    Nat.card (restSet A i) + 1 = Nat.card A := by
  let e : restSet A i ≃ {j : A // j ≠ ⟨i,hi⟩} := {
    toFun := fun j => ⟨restIncl j,rest_ne hi j⟩
    invFun := fun j => ⟨⟨j.val.val,fun h => j.property (Subtype.ext h)⟩, j.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_rest _

theorem selected (hi : i ∈ A) (j : A) :
    j = ⟨i,hi⟩ ∨ ∃ k : restSet A i, restIncl k = j := by
  by_cases h : j.val = i
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨⟨⟨j.val,h⟩,j.property⟩,rfl⟩

namespace Position

variable (T : Position N X s u i)

theorem left_image : T.S.D.left '' (T.S.P.t '' handle) = u i '' handle := by
  rw [← image_comp,image_congr T.left,image_comp,T.d.solid.image]

theorem left_inside : T.S.D.left '' (T.S.P.t '' int4 handle) = u i '' int4 handle := by
  rw [← image_comp,image_congr (T.left.mono (show int4 handle ⊆ handle from inside_subset)),image_comp,
    show T.d.r '' int4 handle = int4 handle from T.d.solid.image_inside 4]

theorem right_image (j : {j // j ≠ i}) :
    T.S.D.right '' (T.S.W.u j '' handle) = u j.val '' handle := by
  rw [← image_comp,image_congr (T.right j)]

theorem right_inside (j : {j // j ≠ i}) :
    T.S.D.right '' (T.S.W.u j '' int4 handle) = u j.val '' int4 handle := by
  rw [← image_comp,image_congr ((T.right j).mono (show int4 handle ⊆ handle from inside_subset))]

/-- Punctured complementary summand with the remaining operations drilled. -/
def rest (A : Set ι) : Region :=
  drill handle T.S.Z.pts (fun j : restSet A i => T.S.W.u j)

def rightDomain (A : Set ι) : Region :=
  T.rest A \ T.S.D.rightBall '' int4 (disk 4)

def leftPiece : Region := T.S.D.left '' strip T.S.P T.S.D.leftBall

def rightPiece (A : Set ι) : Region := T.S.D.right '' T.rightDomain A

theorem strip_sub : strip T.S.P T.S.D.leftBall ⊆
    product13 \ T.S.D.leftBall '' int4 (disk 4) := fun _ hx => ⟨hx.1.1,hx.2⟩

theorem domain_sub (A : Set ι) : T.rightDomain A ⊆
    T.S.Z.pts \ T.S.D.rightBall '' int4 (disk 4) :=
  fun _ hx => ⟨drill_subset hx.1,hx.2⟩

theorem separate {x y : V} (hx : x ∈ product13 \ T.S.D.leftBall '' int4 (disk 4))
    (j : {j // j ≠ i}) (hy : y ∈ T.S.W.u j '' handle) : T.S.D.left x ≠ T.S.D.right y := by
  intro e
  obtain ⟨z,hz,_,hzy⟩ :=
    (T.S.D.overlap _ hx _ ((T.S.rightMaps j).image_subset hy)).mp e
  exact disjoint_left.mp (T.S.rightOff j) ⟨z,sphere_disk 3 hz,hzy⟩ hy

theorem left_clear (j : {j // j ≠ i}) :
    Disjoint T.leftPiece (u j.val '' handle) := by
  rw [← T.right_image j]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact T.separate (T.strip_sub hx) j hy he.symm

theorem right_clear (A : Set ι) : Disjoint (T.rightPiece A) (u i '' handle) := by
  rw [← T.left_image]
  refine disjoint_left.mpr ?_
  rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,he⟩
  exact T.S.across hx (T.domain_sub A hy) he

theorem drilled_left (A : Set ι) :
    T.leftPiece ⊆ drill handle X.pts (fun j : A => u j.val) := by
  rintro _ ⟨x,hx,rfl⟩
  refine mem_drill.mpr ⟨T.S.D.inl.maps (T.strip_sub hx), fun j hj => ?_⟩
  by_cases h : j.val = i
  · change T.S.D.left x ∈ u j.val '' int4 handle at hj
    rw [h,← T.left_inside] at hj
    obtain ⟨y,hy,he⟩ := hj
    have heq := T.S.D.inl.inj (T.S.leftMaps.image_subset (image_mono inside_subset hy))
      (T.strip_sub hx) he
    exact hx.1.2 (heq ▸ hy)
  · exact disjoint_left.mp (T.left_clear ⟨j.val,h⟩) ⟨x,hx,rfl⟩ (image_mono inside_subset hj)

theorem drilled_right (hi : i ∈ A) :
    T.rightPiece A ⊆ drill handle X.pts (fun j : A => u j.val) := by
  rintro _ ⟨y,hy,rfl⟩
  refine mem_drill.mpr ⟨T.S.D.inr.maps (T.domain_sub A hy), fun j hj => ?_⟩
  rcases selected hi j with rfl | ⟨k,rfl⟩
  · exact disjoint_left.mp (T.right_clear A) ⟨y,hy,rfl⟩ (image_mono inside_subset hj)
  · change T.S.D.right y ∈ u k.val.val '' int4 handle at hj
    rw [← T.right_inside k.val] at hj
    obtain ⟨z,hz,he⟩ := hj
    have heq := T.S.D.inr.inj ((T.S.rightMaps k.val).image_subset (image_mono inside_subset hz))
      (T.domain_sub A hy) he
    exact (mem_drill.mp hy.1).2 k (heq ▸ hz)

theorem pieces (hi : i ∈ A) :
    T.leftPiece ∪ T.rightPiece A = drill handle X.pts (fun j : A => u j.val) := by
  refine Subset.antisymm (union_subset (T.drilled_left A) (T.drilled_right hi)) ?_
  intro x hx
  have h := (mem_drill.mp hx).2
  have hxX := drill_subset hx
  rw [← T.S.D.cover] at hxX
  rcases hxX with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · refine Or.inl ⟨y,⟨⟨hy.1,?_⟩,hy.2⟩,rfl⟩
    intro he
    apply h ⟨i,hi⟩
    exact T.left_inside ▸ show T.S.D.left y ∈ T.S.D.left '' (T.S.P.t '' int4 handle)
      from ⟨y,he,rfl⟩
  · refine Or.inr ⟨y,⟨mem_drill.mpr ⟨hy.1,fun k he => ?_⟩,hy.2⟩,rfl⟩
    apply h (restIncl k)
    exact T.right_inside k.val ▸
      show T.S.D.right y ∈ T.S.D.right '' (T.S.W.u k.val '' int4 handle) from ⟨y,he,rfl⟩

theorem ball_in_rest (A : Set ι) : MapsTo T.S.D.rightBall (disk 4) (T.rest A) := by
  intro z hz
  refine mem_drill.mpr ⟨(into_region T.S.D.second).maps hz,fun k hk => ?_⟩
  exact disjoint_left.mp (T.S.rightOff k.val) ⟨z,hz,rfl⟩ (image_mono inside_subset hk)

theorem right_face (D : Shapes) (A : Set ι) {z : V} (hz : z ∈ sphere 3) :
    T.S.D.rightBall z ∈ T.rightDomain A :=
  ⟨T.ball_in_rest A (sphere_disk 3 hz),(ball_edge D T.S.D.second hz).2⟩

theorem identify_face (D : Shapes) {z : V} (hz : z ∈ sphere 3) :
    T.S.D.left (T.S.D.leftBall z) = T.S.D.right (T.S.D.rightBall z) :=
  (T.S.D.overlap _ (ball_edge D T.S.D.first hz) _ (ball_edge D T.S.D.second hz)).mpr
    ⟨z,hz,rfl,rfl⟩

end Position
end Brunnian.Basis
