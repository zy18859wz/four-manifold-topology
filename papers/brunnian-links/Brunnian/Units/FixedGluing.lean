module

public import Brunnian.Units.SphereUnit
public import Brunnian.Partner.FiniteCut

/-!
# The two pieces of a smooth sum of pairs

An embedded piece meeting a smooth surface neatly admits collars
compatible with the surface. To use collar straightening we must
identify the actual outside, its full boundary, and its intersection
with the surface. The pointwise overlap in a sum diagram gives all
three identifications.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner

/-- Puncture a region by deleting the open ball. For a surface this
removes only the part of the surface in that open ball. -/
abbrev punctured (U : Region) (b : V → V) := U \ b '' int4 (disk 4)

/-- A sufficient condition for a neat surface in a piece. It is obtained
by cutting a smooth pair along a round coordinate sphere transverse to
the surface. The plane equation includes the entire closed ball. -/
def NeatCut (A T : Region) : Prop :=
  ∃ (M : Four) (N : Region) (b : V → V), M.Closed ∧ SmoothCore N M.pts ∧
    IsEmb b (disk 4) M.pts ∧ (∀ x ∈ disk 4, b x ∈ N ↔ x 0 = 0 ∧ x 1 = 0) ∧
    A = punctured M.pts b ∧ T = punctured N b

/-- Relative collar straightening for a single hypersurface, in the
presence of a neat submanifold. The inside maps are given on all of
A. The outside map must already be a diffeomorphism of pairs matching
the full boundary values. Only derivatives along the join need be
straightened. Compatible collars are obtained by using collar vector
fields tangent to the surface. -/
def PairPaste : Prop :=
  ∀ {P Q : Four} {A T J K : Region} {a b g : V → V}, P.Closed → Q.Closed →
    ManifoldDim 4 A → IsCompact A → NeatCut A T →
    IsEmb a A P.pts → IsEmb b A Q.pts →
    IsDiff g (P.pts \ a '' int4 A) (Q.pts \ b '' int4 A) →
    EqOn (g ∘ a) b (bd4 A) →
    SmoothCore J P.pts → SmoothCore K Q.pts →
    a '' T = J ∩ a '' A → b '' T = K ∩ b '' A →
    g '' (J \ a '' int4 A) = K \ b '' int4 A →
    ∃ d, IsDiff d P.pts Q.pts ∧ EqOn (d ∘ a) b A ∧ d '' J = K

namespace FixedGluing

variable {X Y P : Four} {K : Tubed X} {L : Tubed Y} {b c f : V → V}

theorem puncture_facts (r : RoundInputs) (hx : X.Closed)
    (hb : IsEmb b (disk 4) (int4 X.pts)) :
    ManifoldDim 4 (punctured X.pts b) ∧ IsCompact (punctured X.pts b) ∧
      bd4 (punctured X.pts b) = b '' sphere 3 := by
  have t : Tubes (disk 4) X.pts (fun _ : Unit => b) :=
    ⟨fun _ => hb,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨ma,_,face⟩ := t.exterior X.manifold (manifold_disk (by decide) (by decide)) r.ballCompact
  have ca := t.compact_exterior X.manifold hx.1
  rw [drill_single] at ma ca face
  refine ⟨ma,ca,?_⟩
  simpa only [hx.2,empty_union,r.ballFace,iUnion_const] using face

theorem seam (r : RoundInputs) (D : SumDiagram X.pts Y.pts P.pts)
    {t : V} (ht : t ∈ sphere 3) : D.left (D.leftBall t) = D.right (D.rightBall t) :=
  (D.overlap _ (Neck.sphere_in_outside r (emb_region D.first) ht) _
    (Neck.sphere_in_outside r (emb_region D.second) ht)).mpr ⟨t,ht,rfl,rfl⟩

theorem outside (r : RoundInputs) (hx : X.Closed)
    (D : SumDiagram X.pts Y.pts P.pts) :
    IsDiff D.right (punctured Y.pts D.rightBall)
      (P.pts \ D.left '' int4 (punctured X.pts D.leftBall)) := by
  apply D.inr.on_image Subset.rfl
  apply Round.outside_region D.inl D.cover
  have face := (puncture_facts r hx D.first).2.2
  change _ = D.left '' bd4 (punctured X.pts D.leftBall)
  rw [face]
  ext z
  constructor
  · rintro ⟨⟨x,hx',rfl⟩,y,hy,eq⟩
    obtain ⟨t,ht,h,_⟩ := (D.overlap _ hx' _ hy).mp eq.symm
    exact ⟨x,⟨t,ht,h⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨⟨_,Neck.sphere_in_outside r (emb_region D.first) ht,rfl⟩,
      _,Neck.sphere_in_outside r (emb_region D.second) ht,(seam r D ht).symm⟩

theorem left_core (r : RoundInputs) (D : SumDiagram X.pts Y.pts P.pts)
    (hk : CutsDisk K D.leftBall) (hl : CutsDisk L D.rightBall) :
    D.left '' punctured K.knot D.leftBall =
      joined K L D ∩ D.left '' punctured X.pts D.leftBall := by
  refine Subset.antisymm (subset_inter subset_union_left
    (image_mono (sdiff_subset_sdiff_left K.knot_subset))) ?_
  rintro _ ⟨h | ⟨y,hy,rfl⟩,hz⟩
  · exact h
  obtain ⟨x,hx,eq⟩ := hz
  have hy' := (sdiff_subset_sdiff_left L.knot_subset) hy
  obtain ⟨t,ht,rfl,rfl⟩ := (D.overlap _ hx _ hy').mp eq
  have hd := (r.ballFace.ge ht).1
  exact ⟨_,⟨(hk _ hd).mpr ((hl _ hd).mp hy.1),hx.2⟩,eq⟩

def swap (D : SumDiagram X.pts Y.pts P.pts) : SumDiagram Y.pts X.pts P.pts :=
  ⟨D.rightBall,D.leftBall,D.right,D.left,D.second,D.first,D.inr,D.inl,
    (union_comm _ _).trans D.cover,by
      intro y hy x hx
      rw [eq_comm,D.overlap x hx y hy]
      exact exists_congr fun _ => and_congr_right fun _ => and_comm⟩

theorem right_core (r : RoundInputs) (hx : X.Closed)
    (D : SumDiagram X.pts Y.pts P.pts)
    (hk : CutsDisk K D.leftBall) (hl : CutsDisk L D.rightBall) :
    D.right '' punctured L.knot D.rightBall =
      joined K L D \ D.left '' int4 (punctured X.pts D.leftBall) := by
  have e := left_core (K := L) (L := K) r (swap D) hl hk
  have h : joined L K (swap D) = joined K L D := union_comm _ _
  rw [h] at e
  change _ = joined K L D ∩ D.right '' punctured Y.pts D.rightBall at e
  refine e.trans ?_
  rw [(outside r hx D).image]
  exact Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,
    fun h => ⟨h.1,joined_subset K L D h.1,h.2⟩⟩

theorem map_piece (hb : IsEmb b (disk 4) (int4 X.pts)) (hf : IsDiff f X.pts X.pts)
    (he : EqOn (f ∘ b) c (disk 4)) :
    IsDiff f (punctured X.pts b) (punctured X.pts c) := by
  apply hf.sdiff ((image_mono inside_subset).trans (emb_region hb).maps.image_subset)
  rw [← image_comp,image_congr (he.mono inside_subset)]

theorem map_core (hb : IsEmb b (disk 4) (int4 X.pts)) (hf : IsDiff f X.pts X.pts)
    (hk : f '' K.knot = K.knot) (he : EqOn (f ∘ b) c (disk 4)) :
    f '' punctured K.knot b = punctured K.knot c := by
  have cut (d : V → V) : punctured K.knot d = K.knot ∩ punctured X.pts d :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,K.knot_subset h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [cut b,hf.inj.image_inter K.knot_subset sdiff_subset,hk,(map_piece hb hf he).image,
    ← cut c]

end FixedGluing
end Brunnian.KnotUnits
