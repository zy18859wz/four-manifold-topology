module

public import Brunnian.Basis.Reduce

/-!
# The remaining circles and the rank-one exterior

Compute the specific surviving generators in the surgery quotient. For
one remaining summand, fill the puncture in its product exterior using
the actual parametrized ball complementary to the puncture of S⁴.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set CoverGroups Subgroup

variable {ι : Type} {s : ℕ} {X N Y : Four} {i : ι} {A : Set ι} {u : ι → V → V}

/-- The surviving circles, with the maps supplied by the *given* surgery
on the specified subfamily, are a marked basis of the new group. -/
theorem survivors [Finite ι] (P : SurgeryInputs) (hY : Y.Closed)
    (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    Tubes handle Y.pts (fun j : {j // j ∉ A} => p ∘ u j.val) ∧
    ∃ c : FreeGroup {j // j ∉ A} ≃* Y.π,
      ∀ j : {j // j ∉ A}, Represents Y (p ∘ u j.val) (c (FreeGroup.of j)) := by
  have hm (j : {j // j ∉ A}) :
      MapsTo (u j.val) handle (drill handle X.pts (fun k : A => u k.val)) :=
    image_subset_iff.mp (hu.omitted j.property)
  constructor
  · constructor
    · intro j
      rw [closed_int hY]
      exact (op.outside.toIsEmb.restrict Subset.rfl
        (fun _ hz => drill_subset (op.outside.maps hz))).comp
          ((hu.emb j.val).restrict Subset.rfl (hm j))
    · intro j k hjk
      refine disjoint_left.mpr ?_
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact disjoint_left.mp (hu.disjoint (Subtype.val_injective.ne hjk)) ⟨x,hx,rfl⟩
        ⟨y,hy,op.outside.inj (hm k hy) (hm j hx) he⟩
  obtain ⟨D,i,j,q,hD,hi,hj,hπ,hq,hker,hcomp⟩ := surgery_quotient P op
    (fun k => b (FreeGroup.of k.val)) (fun k => hb k.val)
  have hk : q.ker = killedBasis b A := by
    rw [hker]
    unfold killedBasis
    apply congrArg normalClosure
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  let c := (survivingBasis b A q.ker hk).trans (QuotientGroup.quotientKerEquivOfSurjective q hq)
  refine ⟨c, fun k => ?_⟩
  have hd : MapsTo (u k.val) (sphere 1) D.pts := by
    rw [hD]
    exact (hm k).mono_left core_subset
  have hr := (through_puncture i hi hπ (hb k.val) hd).map j
  rw [hj,hcomp] at hr
  change Represents Y (p ∘ u k.val)
    (q (i.equiv hπ ((i.equiv hπ).symm (b (FreeGroup.of k.val))))) at hr
  rw [MulEquiv.apply_symm_apply] at hr
  unfold c
  rw [MulEquiv.trans_apply,survivingBasis_of]
  exact hr

namespace Position

variable (T : Position N X 0 u i)

include T

/-- Putting back the puncture in a complementary round four-sphere
removes that entire summand, with the indicated tube unchanged. -/
theorem last (H : GluingInputs) (hN : N.pts = sphere 4) (hX : X.Closed)
    (hu : Tubes handle X.pts u) : Diffeomorphic (X.pts \ u i '' int4 handle) handle := by
  have hZ : Diffeomorphic T.S.Z.pts (sphere 4) := by
    have hr : Diffeomorphic N.pts T.S.Z.pts := T.S.rest
    rw [hN] at hr
    exact hr.symm
  obtain ⟨φ,hφ,hface⟩ := H.puncture hZ T.S.D.second
  let C := T.S.D.right ∘ φ
  let E := product13 \ T.S.P.t '' int4 handle
  let M := X.pts \ u i '' int4 handle
  have hM : ManifoldDim 4 M ∧
      ∀ x ∈ int4 X.pts, x ∉ u i '' handle → x ∈ int4 M := by
    have ht : Tubes handle X.pts (fun _ : Unit => u i) :=
      ⟨fun _ => hu.emb i,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
    simpa only [drill_single,forall_const] using
      H.cut X.manifold H.shapes.handleMan H.shapes.handleCpt ht
  have hE : ManifoldDim 4 E ∧
      ∀ x ∈ int4 product13, x ∉ T.S.P.t '' handle → x ∈ int4 E := by
    have ht : Tubes handle product13 (fun _ : Unit => T.S.P.t) :=
      ⟨fun _ => T.S.P.emb,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
    have hm := T.S.P.P.manifold
    rw [T.S.P.pts] at hm
    simpa only [drill_single,forall_const] using
      H.cut hm H.shapes.handleMan H.shapes.handleCpt ht
  have hC : IsEmb C (disk 4) (int4 M) := by
    refine (T.S.D.inr.comp hφ.toIsEmb).restrict Subset.rfl
      (fun z hz => hM.2 _ (by rw [closed_int hX]; exact T.S.D.inr.maps (hφ.maps hz)) ?_)
    rw [← T.left_image]
    rintro ⟨x,hx,he⟩
    exact T.S.across hx (hφ.maps hz) he
  have hb : IsEmb T.S.D.leftBall (disk 4) (int4 E) := by
    refine T.S.D.first.restrict Subset.rfl (fun z hz => hE.2 _ (T.S.D.first.maps hz) ?_)
    exact fun h => disjoint_left.mp T.S.leftOff ⟨z,hz,rfl⟩ h
  have hcover : T.leftPiece ∪ C '' disk 4 = M := by
    rw [show C '' disk 4 = T.S.D.right ''
      (T.S.Z.pts \ T.S.D.rightBall '' int4 (disk 4)) by unfold C; rw [image_comp,hφ.image]]
    ext x
    constructor
    · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
      · refine ⟨T.S.D.inl.maps (T.strip_sub hy),?_⟩
        rw [← T.left_inside]
        rintro ⟨w,hw,he⟩
        have heq := T.S.D.inl.inj (T.S.leftMaps.image_subset (image_mono inside_subset hw))
          (T.strip_sub hy) he
        exact hy.1.2 (heq ▸ hw)
      · refine ⟨T.S.D.inr.maps hy,?_⟩
        rw [← T.left_inside]
        rintro ⟨w,hw,he⟩
        exact T.S.across (image_mono inside_subset hw) hy he
    · rintro ⟨hx,ho⟩
      rw [← T.S.D.cover] at hx
      rcases hx with ⟨y,hy,rfl⟩ | h
      · refine Or.inl ⟨y,⟨⟨hy.1,?_⟩,hy.2⟩,rfl⟩
        rw [← T.left_inside] at ho
        exact fun h => ho ⟨y,h,rfl⟩
      · exact Or.inr h
  have hc (z : V) (hz : z ∈ sphere 3) : C z = T.S.D.left (T.S.D.leftBall z) :=
    (congrArg T.S.D.right (hface hz)).trans (T.identify_face H.shapes hz).symm
  have hf : IsDiff T.S.D.left (E \ T.S.D.leftBall '' int4 (disk 4))
      (M \ C '' int4 (disk 4)) := by
    apply T.S.D.inl.on_image T.strip_sub
    refine outside_ball H.shapes (into_region hC) hcover ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      have hl := ball_edge H.shapes T.S.D.first hz
      exact ⟨_,⟨avoids (into_region T.S.D.first) T.S.leftOff.symm (sphere_disk 3 hz),
        hl.2⟩,(hc z hz).symm⟩
    · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩
      obtain ⟨z,hz,hzx,_⟩ :=
        (T.S.D.overlap _ (T.strip_sub hx) _ (hφ.maps hy)).mp h.symm
      exact ⟨z,hz,(hc z hz).trans (congrArg T.S.D.left hzx)⟩
  obtain ⟨g,hg,_⟩ := fill H.attach hE.1 hM.1 H.shapes.diskMan H.shapes.diskCpt hb hC hf
    (fun z hz => (hc z (H.shapes.diskFace ▸ hz)).symm)
  exact (show Diffeomorphic E M from ⟨g,hg⟩).symm.trans
    (show Diffeomorphic handle E from ⟨_,T.S.P.exterior⟩).symm

end Position
end Brunnian.Basis
