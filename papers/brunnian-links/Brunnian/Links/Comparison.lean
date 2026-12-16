module

public import Brunnian.Basis.StandardLink
public import Brunnian.Geometry.Reassembly

/-!
# Normal coordinates and invariance of ordinary surgery

We first compare tubular images as sets. The diffeomorphism of the seam
then comes from comparing parametrizations. We extend that change over
the handle, with no assumption that the change is a product map.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

/-- Simultaneous uniqueness of closed tubular neighborhoods of a finite
system of disjoint surfaces with product normal coordinates. -/
def TubeUniqueness : Prop :=
  ∀ {M : Four} {ι : Type} [Finite ι] {u v : ι → V → V},
    Tubes cap M.pts u → Tubes cap M.pts v → (∀ i, u i '' belt = v i '' belt) →
    ∃ g, IsDiff g M.pts M.pts ∧ (∀ i, EqOn g id (u i '' belt)) ∧
      ∀ i, g '' (u i '' cap) = v i '' cap

variable {ι : Type} {D C : LinkData ι} {f g : V → V}

theorem Meridian.reparam {X : Four} {x : X.π} {u r : V → V}
    (h : Meridian X u x) (hr : IsDiff r seam seam) :
    Meridian X (u ∘ r) x := by
  obtain ⟨A,i,e,hA,hi,rfl⟩ := h
  have d : IsDiff r A.pts A.pts := by rw [hA]; exact hr
  let j := Emb.ofMap A A d.toIsEmb
  let a := j.equiv (j.bijective d)
  exact ⟨A,i.comp j,e.trans a.symm,hA,fun _ hz => hi (hr.maps hz),
    congrArg i.π (a.apply_symm_apply (e zGen))⟩

/-- Comparing any two parametrizations of diffeomorphic images. -/
theorem coordinates_of_images {H X Y : Region} {u v : V → V}
    (hu : IsEmb u H X) (hv : IsEmb v H Y) (hf : IsDiff f X Y)
    (he : f '' (u '' H) = v '' H) :
    ∃ r, IsDiff r H H ∧ EqOn (f ∘ u) (v ∘ r) H := by
  obtain ⟨a,ha,_,hr⟩ := hv.onto_image.inverse_exists
  have t := hf.toIsEmb.on_image hu.maps.image_subset he
  exact ⟨_,ha.comp (t.comp hu.onto_image),fun z hz =>
    (hr (t.maps ⟨z,hz,rfl⟩)).symm⟩

/-- A change of coordinates on the boundary of each component. -/
def OnFaces (D C : LinkData ι) (f : V → V) : Prop :=
  ∀ i, ∃ r, IsDiff r seam seam ∧ EqOn (f ∘ D.u i) (C.u i ∘ r) seam

theorem OnFaces.transport (h : OnFaces D C f) (hf : IsDiff f D.X.pts C.X.pts)
    (hb : D.HasBasis) : C.HasBasis := by
  obtain ⟨b,hb⟩ := hb
  let j := Emb.ofMap D.X C.X hf.toIsEmb
  refine ⟨b.trans (j.equiv (j.bijective hf)),fun i => ?_⟩
  obtain ⟨r,hr,he⟩ := h i
  obtain ⟨s,hs,_,hrs⟩ := hr.inverse_exists
  exact ((((hb i).map j).congr he).reparam hs).congr
    (fun z hz => congrArg (C.u i) (hrs hz))

theorem OnFaces.extension (h : OnFaces D C f) (lp : HandleExtension) :
    ∃ r : ι → V → V, (∀ i, IsDiff (r i) handle handle) ∧
      ∀ i, EqOn (f ∘ D.u i) (C.u i ∘ r i) seam := by
  choose a ha ea using h
  choose r hr er using (fun i => lp (a i) (ha i))
  exact ⟨r,hr,fun i z hz => (ea i hz).trans (congrArg (C.u i) (er i hz).symm)⟩

variable [Finite ι]

theorem compare_tubes (P : LinkInputs) (uniq : TubeUniqueness) (s : LinkShapes)
    (hf : IsDiff f (sphere 4) (sphere 4)) (he : ∀ i, f '' D.L i = C.L i) :
    ∃ g, IsDiff g (sphere 4) (sphere 4) ∧ IsDiff g D.X.pts C.X.pts ∧
      OnFaces D C g ∧ (∀ i, g '' (D.u i '' cap) = C.u i '' cap) ∧
      (∀ i, g '' D.L i = C.L i) := by
  obtain ⟨S,hS,_,_⟩ := P.round
  have a : Tubes cap S.pts (fun i => f ∘ D.u i) := by rw [hS]; exact D.tubes.post hf
  have b : Tubes cap S.pts C.u := by rw [hS]; exact C.tubes
  obtain ⟨k,hk,hfix,hfull⟩ := uniq a b (fun i => by rw [image_comp]; exact he i)
  rw [hS] at hk
  have hd := hk.comp hf
  have ht (i : ι) : (k ∘ f) '' (D.u i '' cap) = C.u i '' cap := by
    rw [image_comp]
    simpa only [image_comp] using hfull i
  have ti (i : ι) := hd.toIsEmb.on_image (D.tubes.maps i).image_subset (ht i)
  have hi (i : ι) : (k ∘ f) '' (D.u i '' int4 cap) = C.u i '' int4 cap := by
    rw [(D.tubes.emb i).onto_image.image_inside 4,(C.tubes.emb i).onto_image.image_inside 4]
    exact (ti i).image_inside 4
  refine ⟨_,hd,?_,?_,ht,?_⟩
  · rw [D.Xpts,C.Xpts]
    exact hd.sdiff (iUnion_subset fun i => (image_mono inside_subset).trans
      (D.tubes.maps i).image_subset) ((image_iUnion ..).trans (iUnion_congr hi))
  · intro i
    obtain ⟨r,hr,er⟩ := coordinates_of_images (Partner.emb_region (D.tubes.emb i))
      (Partner.emb_region (C.tubes.emb i)) hd (ht i)
    have hs : IsDiff r seam seam := by rw [← s.capFace]; exact hr.on_edge 4
    exact ⟨r,hs,er.mono seam_subset_cap⟩
  · intro i
    have h := hfix i
    rw [image_comp] at h
    change EqOn k id (f '' D.L i) at h
    rw [image_comp,image_congr h,image_id]
    exact he i

theorem OnFaces.outside (h : OnFaces D C f) (P : SurgeryInputs)
    (std : HandleFacts) (lp : HandleExtension) :
    ∃ (j : Emb C.X C.Y) (r : ι → V → V),
      IsDiff j.f C.X.pts (drill handle C.Y.pts C.v) ∧ (∀ i, IsDiff (r i) handle handle) ∧
      ∀ i, EqOn ((j.f ∘ f ∘ D.p) ∘ D.v i) (C.v i ∘ r i) (bd4 handle) := by
  obtain ⟨j,_,hj,hj',_⟩ := C.in_surgery P std
  obtain ⟨r,hr,he⟩ := h.extension lp
  refine ⟨j,r,hj',hr,fun i z hz => ?_⟩
  have hs := std.boundary.le hz
  have a : r i z ∈ seam := std.boundary.le ((hr i).on_edge 4 |>.maps hz)
  exact (congrArg (j.f ∘ f) (D.surgery.seamEq i z hs)).trans
    ((congrArg j.f (he i hs)).trans (hj i a))

theorem OnFaces.surgery_diff (h : OnFaces D C f) (P : SurgeryInputs)
    (std : HandleFacts) (lp : HandleExtension) (paste : RelativePaste)
    (hf : IsDiff f D.X.pts C.X.pts) : Diffeomorphic D.Y.pts C.Y.pts := by
  obtain ⟨j,r,hj,hr,e⟩ := h.outside P std lp
  obtain ⟨H,hH⟩ := std.model
  have hm : ManifoldDim 4 handle := hH ▸ H.manifold
  obtain ⟨g,hg,_⟩ := D.surgery.old.smooth_extend C.surgery.old paste D.closed C.closed
    std.compact hm hr (hj.comp (hf.comp D.outside)) e
  exact ⟨g,hg⟩

theorem OnFaces.surgery_top (h : OnFaces D C f) (P : SurgeryInputs)
    (std : HandleFacts) (lp : HandleExtension) (hf : TopIso f D.X.pts C.X.pts) :
    Homeomorphic D.Y.pts C.Y.pts := by
  obtain ⟨j,r,hj,hr,e⟩ := h.outside P std lp
  obtain ⟨q,hq,_,_⟩ := D.outside.inverse_exists
  have hc : IsCompact (drill handle D.Y.pts D.v) := by
    rw [← hq.image]
    exact D.compact.image_of_continuousOn hq.smooth.continuousOn
  obtain ⟨g,hg,_⟩ := D.surgery.old.top_extend C.surgery.old std.compact hr
    (hj.top.comp (hf.comp D.outside.top)) hc e
  exact hg.homeomorphic

end Brunnian
