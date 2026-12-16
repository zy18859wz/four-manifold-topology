module

public import Brunnian.Satellite.Criterion
public import Brunnian.Geometry.Reassembly

/-!
# Replacement in the closed ordinary surgery manifold

The prescribed axis seam must survive the smoothing of the ordinary surgery
seams. We straighten on the outside of the handle family and protect the
whole closed axis tube. The companion need not have cyclic fundamental group.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} [Finite ι] {U D : LinkData ι}

theorem LinkData.surgery_disjoint (std : HandleFacts) (face : bd4 cap = seam)
    {i : Emb D.X D.Y} (di : IsDiff i.f D.X.pts (drill handle D.Y.pts D.v))
    (hi : LeftInvOn D.p i.f D.X.pts) :
    Disjoint (i.f '' int4 D.X.pts) (solids handle D.v) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ h
  have hb := (D.surgery.old.meet std.compact).le ⟨h,di.maps (inside_subset hx)⟩
  rw [D.surgery.old.boundary std.compact,std.boundary] at hb
  obtain ⟨k,z,hz,e⟩ := mem_iUnion.mp hb
  have he := ((D.surgery.seamEq k z hz).symm.trans (congrArg D.p e)).trans
    (hi (inside_subset hx))
  exact disjoint_left.mp (D.tube_outside face k) ⟨z,seam_subset_cap hz,he⟩ hx

/-- Fill matching handle families while retaining a prescribed outside
map on the part of a compact protected region that has not been removed. -/
theorem Tubes.fill_away {X Y : Four} {u v : ι → V → V} {C A B : Region} {p : V → V}
    (h : Tubes handle X.pts u) (k : Tubes handle Y.pts v)
    (std : HandleFacts) (paste : RelativePaste) (cx : X.Closed) (cy : Y.Closed)
    (hc : IsCompact C) (hac : A ⊆ C) (hcu : Disjoint C (solids handle u))
    (hbv : Disjoint B (solids handle v))
    (hp : IsDiff p (drill handle X.pts u \ A) (drill handle Y.pts v \ B))
    (face : ∀ i, EqOn (p ∘ u i) (v i) seam) :
    ∃ d, IsDiff d (X.pts \ A) (Y.pts \ B) ∧ EqOn d p ((C \ A) ∩ X.pts) := by
  obtain ⟨H,hH⟩ := std.model
  have hm : ManifoldDim 4 handle := hH ▸ H.manifold
  let r := fun _ : ι => (id : V → V)
  obtain ⟨g,hg,he⟩ := h.assemble k std.compact (r := r) (fun _ => .id _)
  have agree : EqOn g p (bd4 (solids handle u)) :=
    h.compatible std.compact he (fun i z hz => face i (std.boundary.le hz))
  have data : PasteData X.pts Y.pts (solids handle u) A id g p := by
    refine ⟨.incl h.solids_sub,Partner.emb_target hg.toIsEmb k.solids_sub,?_,
      fun _ hx => (agree hx).symm,?_⟩
    · rw [image_id,← h.drill_eq std.compact]
      exact hp.toIsEmb.restrict Subset.rfl (fun _ hx => (hp.maps hx).1.1)
    · rw [image_id,← h.drill_eq std.compact,hp.image,
        show g '' int4 (solids handle u) = int4 (solids handle v) from hg.image_inside 4,
        k.drill_eq std.compact]
      exact disjoint_left.mpr fun _ hx hy => hx.1.2 hy
  obtain ⟨d,hd,_,fix,im⟩ := paste cx cy (h.manifold std.compact hm) (h.compact std.compact)
    data hc hac (by rw [image_id]; exact hcu)
  rw [image_id,← h.drill_eq std.compact,hg.image,hp.image] at im
  have cover : d '' (X.pts \ A) = Y.pts \ B := by
    rw [im]
    ext y
    constructor
    · rintro (hy|hy)
      · exact ⟨k.solids_sub hy,fun hb => disjoint_left.mp hbv hb hy⟩
      · exact ⟨hy.1.1,hy.2⟩
    · rintro ⟨hy,hb⟩
      exact ((k.cover std.compact).ge hy).imp_right (fun e => ⟨e,hb⟩)
  exact ⟨d,hd.on_image Subset.rfl cover,fix⟩

namespace Satellite

variable {M : Four} {K : Tubed M} {w : FreeGroup ι}

/-- The two exterior inclusions used in ordinary surgery. On taking out
the axis tube on the unlink side and the companion exterior on the other
side, the outside diffeomorphism agrees with f on the entire axis boundary.
Here U.Y has the smooth type Jₘ, as certified by the recognition theorem. -/
structure SurgeryReplacement (S : Satellite K w U D) where
  i : Emb U.X U.Y
  j : Emb D.X D.Y
  left : IsDiff i.f U.X.pts (drill handle U.Y.pts U.v)
  right : IsDiff j.f D.X.pts (drill handle D.Y.pts D.v)
  leftEq : LeftInvOn U.p i.f U.X.pts
  rightEq : LeftInvOn D.p j.f D.X.pts
  oldAxis : IsEmb (i.f ∘ S.t) handle (int4 U.Y.pts)
  companion : IsEmb j.f K.ext.pts (int4 D.Y.pts)
  g : V → V
  outside : IsDiff g (U.Y.pts \ (i.f ∘ S.t) '' int4 handle) (D.Y.pts \ j.f '' int4 K.ext.pts)
  seamEq : EqOn (g ∘ i.f ∘ S.t) (j.f ∘ S.f ∘ S.t) seam

theorem surgery_replace (S : Satellite K w U D) (P : AxisInputs) (R : RecognitionInputs) :
    IsJ (Nat.card ι) U.Y ∧ Nonempty (SurgeryReplacement S) := by
  obtain ⟨i,_,_,di,hi⟩ := U.in_surgery R.basis.surgery P.std
  obtain ⟨j,_,ej,dj,hj⟩ := D.in_surgery R.basis.surgery P.std
  have et : IsEmb (i.f ∘ S.t) handle U.Y.pts :=
    i.emb.comp (Partner.emb_region S.tube)
  have sub := (S.companion_inside P).trans inside_subset
  have sk : int4 K.ext.pts ⊆ D.X.pts := inside_subset.trans sub
  have st : S.t '' int4 handle ⊆ U.X.pts :=
    (image_mono inside_subset).trans (Partner.emb_region S.tube).maps.image_subset
  have e₁ : (i.f ∘ S.t) '' int4 handle ⊆ drill handle U.Y.pts U.v := by
    rw [image_comp]
    exact (image_mono st).trans di.maps.image_subset
  have e₂ : U.p '' ((i.f ∘ S.t) '' int4 handle) = S.t '' int4 handle := by
    rw [image_comp]
    exact LeftInvOn.undo_image hi st rfl
  let p := j.f ∘ S.f ∘ U.p
  have dp : IsDiff p (drill handle U.Y.pts U.v \ (i.f ∘ S.t) '' int4 handle)
      (drill handle D.Y.pts D.v \ j.f '' int4 K.ext.pts) :=
    (dj.sdiff sk rfl).comp ((S.exterior_replace P).comp (U.outside.sdiff e₁ e₂))
  have face (k : ι) : EqOn (p ∘ U.v k) (D.v k) seam := by
    intro x hx
    change j.f (S.f (U.p (U.v k x))) = D.v k x
    rw [U.surgery.seamEq k x hx]
    exact (congrArg j.f (congrFun (S.coordinates k).symm x)).trans (ej k hx)
  have left : Disjoint ((i.f ∘ S.t) '' handle) (solids handle U.v) := by
    rw [image_comp]
    exact (LinkData.surgery_disjoint P.std P.shapes.capFace di hi).mono_left
      (image_mono S.tube.maps.image_subset)
  have right : Disjoint (j.f '' int4 K.ext.pts) (solids handle D.v) :=
    (LinkData.surgery_disjoint P.std P.shapes.capFace dj hj).mono_left
      (image_mono (inside_subset.trans (S.companion_inside P)))
  obtain ⟨g,dg,fix⟩ := U.surgery.old.fill_away D.surgery.old P.std R.paste U.closed D.closed
    (P.std.compact.image_of_continuousOn et.smooth.continuousOn)
    (image_mono inside_subset) left right dp face
  refine ⟨(U.standard R S.unlink).1,⟨⟨i,j,di,dj,hi,hj,?_,?_,g,dg,?_⟩⟩⟩
  · rw [int4,Body.int_eq_of_closed U.closed]
    exact et
  · rw [int4,Body.int_eq_of_closed D.closed]
    exact j.emb.restrict sub (fun _ hx => j.emb.maps (sub hx))
  · intro x hx
    have h := P.std.boundary.ge hx
    have ne : (i.f ∘ S.t) x ∉ (i.f ∘ S.t) '' int4 handle := by
      rintro ⟨y,hy,e⟩
      exact h.2 (et.inj (inside_subset hy) h.1 e ▸ hy)
    have stay := fix (show (i.f ∘ S.t) x ∈
        (((i.f ∘ S.t) '' handle) \ (i.f ∘ S.t) '' int4 handle) ∩ U.Y.pts from
      ⟨⟨⟨x,h.1,rfl⟩,ne⟩,et.maps h.1⟩)
    exact stay.trans (congrArg (j.f ∘ S.f) (hi (inside_subset (S.tube.maps h.1))))

end Satellite

end Brunnian
