module

public import Brunnian.Basis.Collars

/-!
# Replacing a punctured product summand by a ball

Use the actual change of solid tube coordinates on the opposite hemisphere
of S¹ × S³. After capping, the two pieces give a punctured round S⁴. We
match the *parametrized* 4-ball face and keep a spanning disk for the belt
inside the replacement. No recognition result for surgery is assumed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {b f v : V → V} {Y : Four}

theorem seam_map (D : Shapes) (d : Reframe) : IsDiff d.r seam seam := by
  have h : IsDiff d.r (bd4 handle) (bd4 handle) := d.solid.on_edge 4
  rwa [D.handleFace] at h

/-- Match the two exteriors, including the specified actual framing. -/
theorem compare_exteriors (D : Shapes) (P : ProductModel) (M : RoundModel) (d : Reframe) :
    ∃ Q, IsDiff Q (product13 \ P.t '' int4 handle) (M.S.pts \ M.c '' int4 cap) ∧
      ∀ z ∈ seam, Q (P.t z) = M.c (d.r z) := by
  obtain ⟨a,ha,hal,_⟩ := P.exterior.inverse_exists
  refine ⟨M.other ∘ d.r ∘ a, M.exterior.comp (d.solid.comp ha), fun z hz => ?_⟩
  rw [comp_apply,comp_apply,← P.equator hz,hal (seam_handle hz)]
  exact M.equator ((seam_map D d).maps hz)

theorem seam_ext (P : ProductModel) {z : V} (hz : z ∈ seam) :
    P.t z ∈ product13 \ P.t '' int4 handle :=
  P.equator hz ▸ P.exterior.maps (seam_handle hz)

/-- The remaining punctured part of the exterior. -/
def strip (P : ProductModel) (b : V → V) : Region :=
  (product13 \ P.t '' int4 handle) \ b '' int4 (disk 4)

theorem cap_clear (D : Shapes) (P : ProductModel) (d : Reframe) (M : RoundModel)
    (hb : IsEmb b (disk 4) (int4 product13)) (ho : Disjoint (b '' disk 4) (P.t '' handle))
    {Q : V → V} (hq : IsDiff Q (product13 \ P.t '' int4 handle) (M.S.pts \ M.c '' int4 cap))
    (hs : ∀ z ∈ seam, Q (P.t z) = M.c (d.r z)) :
    Disjoint ((Q ∘ b) '' disk 4) (M.c '' cap) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hm := avoids (into_region hb) ho.symm hx
  have hby : y ∈ bd4 cap := ⟨hy, fun hi => (hq.maps hm).2 ⟨y,hi,he⟩⟩
  rw [D.capFace] at hby
  obtain ⟨z,hz,rfl⟩ := (seam_map D d).onto hby
  have eq := hq.inj (seam_ext P hz) hm ((hs z hz).trans he)
  exact disjoint_left.mp ho ⟨x,hx,rfl⟩ ⟨z,seam_handle hz,eq⟩

/-- The standard spanning ball can be chosen to miss the puncture. -/
theorem round_span (H : GluingInputs) (M : RoundModel)
    (hb : IsEmb b (disk 4) (int4 M.S.pts)) (ho : Disjoint (b '' disk 4) (M.c '' cap)) :
    ∃ r, IsEmb r (disk 3) (M.S.pts \ b '' int4 (disk 4)) ∧ r '' sphere 2 = M.c '' belt := by
  obtain ⟨r,hr,he⟩ := M.spans
  have ht : Tubes cap M.S.pts (fun _ : Unit => M.c) :=
    ⟨fun _ => M.emb, fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨a,ha,_,he'⟩ := span_away H M.closed ht hb
    (fun _ => ho.mono_right (image_mono (show belt ⊆ cap from fun _ h => h.1)))
    ⟨fun _ => r, fun _ => hr, fun _ _ h => False.elim (h (Subsingleton.elim _ _)), fun _ => he⟩
  exact ⟨a (), (ha ()).restrict Subset.rfl (fun _ hx =>
    ⟨((ha ()).maps hx).1,fun h => ((ha ()).maps hx).2 (image_mono inside_subset h)⟩),he' ()⟩

/-- The 4-ball that fills the puncture left by removing a product summand. -/
structure Replacement (P : ProductModel) (Y : Four) (b f v : V → V) where
  C : V → V
  emb : IsEmb C (disk 4) Y.pts
  image : C '' disk 4 = f '' strip P b ∪ v '' cap
  boundary : ∀ z ∈ sphere 3, C z = f (b z)
  spans : ∃ r, IsEmb r (disk 3) (C '' disk 4) ∧ r '' sphere 2 = v '' belt

theorem replace (H : GluingInputs) (P : ProductModel) (d : Reframe)
    (hb : IsEmb b (disk 4) (int4 product13)) (ho : Disjoint (b '' disk 4) (P.t '' handle))
    (hv : IsEmb v cap (int4 Y.pts)) (hf : IsEmb f (strip P b) (Y.pts \ v '' int4 cap))
    (hs : ∀ z ∈ seam, f (P.t z) = v (d.r z)) :
    Nonempty (Replacement P Y b f v) := by
  obtain ⟨M⟩ := H.round
  obtain ⟨Q,hq,hseam⟩ := compare_exteriors H.shapes P M d
  let a := Q ∘ b
  let T := M.S.pts \ a '' int4 (disk 4)
  have hbm := avoids (into_region hb) ho.symm
  have ha : IsEmb a (disk 4) (int4 M.S.pts) := by
    rw [closed_int M.closed]
    exact (hq.toIsEmb.comp (hb.restrict Subset.rfl hbm)).restrict Subset.rfl
      (fun _ hx => (hq.maps (hbm hx)).1)
  have hclear := cap_clear H.shapes P d M hb ho hq hseam
  have hcut : ManifoldDim 4 T ∧
      ∀ x ∈ int4 M.S.pts, x ∉ a '' disk 4 → x ∈ int4 T := by
    have ht : Tubes (disk 4) M.S.pts (fun _ : Unit => a) :=
      ⟨fun _ => ha, fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
    simpa only [drill_single, forall_const] using
      H.cut M.S.manifold H.shapes.diskMan H.shapes.diskCpt ht
  have hc : IsEmb M.c cap (int4 T) := by
    refine M.emb.restrict Subset.rfl (fun y hy => hcut.2 _ (M.emb.maps hy) ?_)
    exact fun h => disjoint_left.mp hclear h ⟨y,hy,rfl⟩
  have hQ : IsDiff Q (strip P b) (T \ M.c '' int4 cap) := by
    unfold T
    rw [Set.sdiff_sdiff_comm]
    exact hq.sdiff ((image_mono inside_subset).trans hbm.image_subset) (image_image _ _ _)
  obtain ⟨k,hk,hkQ,_⟩ := hQ.inverse_exists
  have hsec (z : V) (hz : z ∈ seam) : P.t z ∈ strip P b := by
    refine ⟨seam_ext P hz, fun h => ?_⟩
    exact disjoint_left.mp ho (image_mono inside_subset h) ⟨z,seam_handle hz,rfl⟩
  have hface (y : V) (hy : y ∈ bd4 cap) : (f ∘ k) (M.c y) = v y := by
    rw [H.shapes.capFace] at hy
    obtain ⟨z,hz,rfl⟩ := (seam_map H.shapes d).onto hy
    rw [comp_apply, ← hseam z hz, hkQ (hsec z hz), hs z hz]
  obtain ⟨g,hg,hgf,hgi,hgb⟩ := H.attach hcut.1 Y.manifold
    H.shapes.capMan H.shapes.capCpt hc hv (hf.comp hk.toIsEmb) hface
    H.shapes.beltCpt H.shapes.beltInt
  obtain ⟨φ,hφ,he⟩ := H.puncture (show Diffeomorphic M.S.pts (sphere 4)
    from M.pts ▸ Diffeomorphic.refl M.S.pts) ha
  have hIm : (g ∘ φ) '' disk 4 = g '' T := by rw [image_comp,hφ.image]
  refine ⟨⟨g ∘ φ,hg.comp hφ.toIsEmb, ?_, ?_, ?_⟩⟩
  · rw [hIm,image_decomp hc g,image_congr hgf,image_comp,hk.image,hgi]
  · intro z hz
    have hZ : b z ∈ strip P b :=
      ⟨hbm (sphere_disk 3 hz),(ball_edge H.shapes hb hz).2⟩
    rw [comp_apply,he hz]
    exact (hgf (hQ.maps hZ)).trans (congrArg f (hkQ hZ))
  · obtain ⟨r,hr,hrb⟩ := round_span H M ha hclear
    rw [hIm]
    refine ⟨g ∘ r,hg.onto_image.toIsEmb.comp hr,?_⟩
    rw [image_comp,hrb,image_image]
    exact image_congr fun _ hz => hgb _ hz

end Brunnian.Basis
