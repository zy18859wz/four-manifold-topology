module

public import Brunnian.Units.Sides

/-!
# The exterior of a connected sum

The gluing sphere is the equator of the round model. Equality on the
whole equator supplies the overlap equation of an ordinary connected
sum. The two knot disks join to the core of the capped product.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Stereo Partner

variable {A B P X Y Z : Four} {μ ν : V → V} {K : Tubed X} {L : Tubed Y} {T : Tubed Z}

namespace Neck

theorem overlap_subset (std : HandleFacts) {η i j : V → V} (eη : IsEmb η neck Z.pts)
    (F : EndData 1 A Z μ i η) (G : EndData (-1) B Z ν j η)
    (disj : Disjoint (i '' A.pts) (j '' B.pts)) :
    (i '' A.pts ∪ η '' side 1) ∩ (j '' B.pts ∪ η '' side (-1)) ⊆ η '' (ball 1 '' sphere 3) := by
  have hf := no_crossing std (by norm_num) eη F
  have hg := no_crossing std (by norm_num) eη G
  rw [neg_neg] at hg
  rintro _ ⟨h|h,k|k⟩
  · exact False.elim (disjoint_left.mp disj h k)
  · exact False.elim (disjoint_left.mp hf h k)
  · exact False.elim (disjoint_left.mp hg k h)
  · exact image_mono side_meet ((eη.inj.image_inter
      (show side 1 ⊆ neck from inter_subset_left)
      (show side (-1) ⊆ neck from inter_subset_left)).ge ⟨h,k⟩)

/-- Gluing law for arbitrary closed ambient manifolds with the indicated
tubes. The markings on the compact exterior pieces may be prescribed via
any identifications satisfying the pointwise seam equations. -/
theorem join (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion) (p : RelativePaste)
    (cx : X.Closed) (cy : Y.Closed) (cz : Z.Closed) (ca : A.Compact) (cb : B.Compact)
    (C : Capping A μ K) (C' : Capping B ν L)
    (D : PairDiagram A B μ ν T.ext) (same : EqOn D.shell T.tube seam) :
    ∃ S : SumDiagram X.pts Y.pts Z.pts, FixedBall 1 K S.leftBall ∧
      FixedBall (-1) L S.rightBall ∧ joined K L S = T.knot := by
  obtain ⟨η,eη,F,G,cover,core⟩ := connect r std p cz D same
  obtain ⟨b,i,U⟩ := make_side r std m p cx cz ca (by norm_num) C eη F
  obtain ⟨c,j,W⟩ := make_side r std m p cy cz cb (by norm_num) C' eη G
  have union : i '' (X.pts \ b '' int4 (disk 4)) ∪
      j '' (Y.pts \ c '' int4 (disk 4)) = Z.pts := by
    rw [U.region,W.region,union_union_union_comm,← image_union,side_union,
      union_comm,← union_assoc,cover]
  have meet (x) (hx : x ∈ X.pts \ b '' int4 (disk 4))
      (y) (hy : y ∈ Y.pts \ c '' int4 (disk 4)) :
      i x = j y ↔ ∃ z ∈ sphere 3, b z = x ∧ c z = y := by
    constructor
    · intro he
      have h₁ := U.region.le ⟨x,hx,rfl⟩
      have h₂ := W.region.le ⟨y,hy,he.symm⟩
      obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := overlap_subset std eη F G D.disjoint ⟨h₁,h₂⟩
      refine ⟨z,hz,U.emb.inj (sphere_in_outside r (emb_region U.ballEmb) hz) hx ?_,
        W.emb.inj (sphere_in_outside r (emb_region W.ballEmb) hz) hy ?_⟩
      · exact (U.boundary z hz).trans e
      · rw [W.boundary _ hz,ball_eq (-1) 1 hz,e,he]
    · rintro ⟨z,hz,rfl,rfl⟩
      rw [U.boundary _ hz,W.boundary _ hz,ball_eq (-1) 1 hz]
  let S : SumDiagram X.pts Y.pts Z.pts :=
    ⟨b,c,i,j,U.ballEmb,W.ballEmb,U.emb,W.emb,union,meet⟩
  refine ⟨S,U.cut,W.cut,?_⟩
  change i '' (K.knot \ b '' int4 (disk 4)) ∪ j '' (L.knot \ c '' int4 (disk 4)) = T.knot
  rw [U.core,W.core,← image_union,← inter_union_distrib_left,side_union,
    inter_eq_self_of_subset_left (belt_neck std),core]

end Neck

/-- Given the marked product, construct an oriented sum with precisely
that exterior up to a smooth change of realization. Both the ambient
sum and the sphere inside it are exhibited. -/
theorem sum_with_product (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion)
    (p : RelativePaste) (f : FillingTheorem) (cx : X.Closed) (cy : Y.Closed)
    (ca : A.Compact) (cb : B.Compact) (cp : P.Compact)
    (C : Capping A μ K) (C' : Capping B ν L) (G : PairDiagram A B μ ν P) :
    ∃ (Z : Four) (T : Tubed Z) (D : SumDiagram X.pts Y.pts Z.pts), Z.Closed ∧
      Diffeomorphic P.pts T.ext.pts ∧ FixedBall 1 K D.leftBall ∧
      FixedBall (-1) L D.rightBall ∧ joined K L D = T.knot := by
  obtain ⟨Z,T,D,cz,e,he⟩ := product_closed r std f cp G
  obtain ⟨S,hs,ht,eq⟩ := Neck.join r std m p cx cy cz ca cb C C' D he
  exact ⟨Z,T,S,cz,e,hs,ht,eq⟩

/-- Exterior comparison with arbitrary compatible cutting charts and
a smooth knot on the glued manifold. -/
theorem sum_pair_comparison (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion)
    (p : RelativePaste) (f : FillingTheorem) (w : SumIndependence)
    {K L : Tubed X} (hx : X.pts = sphere 4) (sense : SameSense K L)
    (cz : Z.Closed) (S : SumDiagram X.pts X.pts Z.pts) (o : OrientedSum K L S)
    (smooth : SmoothCore (joined K L S) Z.pts)
    (cp : P.Compact) (G : PairDiagram K.ext L.ext K.mark L.mark P) :
    ∃ (W : Four) (T : Tubed W), W.Closed ∧ Diffeomorphic P.pts T.ext.pts ∧
      ∃ d, IsDiff d Z.pts W.pts ∧ d '' (joined K L S) = T.knot := by
  have cx := r.closed hx
  obtain ⟨W,T,D,cw,e,hd,he,eq⟩ :=
    sum_with_product r std m p f cx cx K.compact L.compact cp K.capping L.capping G
  have hc : SmoothCore (joined K L D) W.pts := by rw [eq]; exact T.smooth_core
  obtain ⟨d,ed,matchCore⟩ := w hx cz cw K L sense S D o ⟨hd.oriented,he.oriented⟩ smooth hc
  exact ⟨W,T,cw,e,d,ed,matchCore.trans eq⟩

end Brunnian.KnotUnits
