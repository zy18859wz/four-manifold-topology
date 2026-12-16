module

public import Brunnian.Pairs.Simultaneous

/-!
# Continuing embeddings across a compact face in a smooth pair

First continue the ambient coordinates. Retraction onto the target
surface gives a compatible prescription on the source surface. Combine
the prescriptions, retract to the ambient manifold, then use the local
inverse theorem. Equal dimension gives local surjectivity on the surface.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner
open scoped ContDiff

variable {X Y A T J C : Region} {x : V} {f F : V → V}

theorem restricted_near (d : NearDiff F X Y x) (tx : T ⊆ X)
    (hx : x ∈ inside 2 T) (hy : F x ∈ inside 2 J)
    (m : ∀ᶠ y in 𝓝[T] x, F y ∈ J) : NearDiff F T J x := by
  obtain ⟨U,_,hu,_,hxU,h⟩ := d
  obtain ⟨O,ho,hxO,k⟩ := open_near m
  have e := h.restrict_image
    (show T ∩ (U ∩ O) ⊆ X ∩ U from fun _ hz => ⟨tx hz.1,hz.2.1⟩)
  have sub : F '' (T ∩ (U ∩ O)) ⊆ J :=
    image_subset_iff.mpr (fun _ hz => k _ ⟨hz.1,hz.2.2⟩)
  have i : x ∈ inside 2 (T ∩ (U ∩ O)) := by
    rw [inside_inter_open _ _ (hu.inter ho)]
    exact ⟨hx,hxU.2,hxO⟩
  obtain ⟨W,hw,hxW,eq,_⟩ := chart_neighborhood sub
    ((e.image_inside 2).le (mem_image_of_mem F i)) hy.2 Subset.rfl
  refine (NearDiff.of_diff e i.1).change ?_ ?_
  · filter_upwards [(hu.inter ho).mem_nhds i.1.2] with y hy
    exact ⟨fun h => ⟨h,hy⟩,And.left⟩
  · filter_upwards [hw.mem_nhds hxW] with y hy
    exact ⟨fun h => (eq.le ⟨h,hy⟩).1,fun h => (eq.ge ⟨h,hy⟩).1⟩

theorem continued_near (ma : ManifoldDim 4 A) (ax : A ⊆ X)
    (ha : x ∈ A) (hx : x ∈ int4 X) (hy : f x ∈ int4 Y)
    (h : ∃ U : Region, IsOpen U ∧ x ∈ U ∧ IsEmb f (A ∩ U) Y)
    (sm : ContDiff ℝ ∞ F) (m : ∀ᶠ z in 𝓝 x, F z ∈ Y)
    (e : F =ᶠ[𝓝[A] x] f) : NearDiff F X Y x := by
  obtain ⟨U,hu,hxU,hf⟩ := h
  obtain ⟨O,ho,hxO,p⟩ := open_near e
  have s : A ∩ (U ∩ O) ⊆ A ∩ U := fun _ q => ⟨q.1,q.2.1⟩
  have a : IsEmb F (A ∩ (U ∩ O)) Y :=
    (hf.restrict s (hf.maps.mono_left s)).congr (fun _ q => p _ ⟨q.1,q.2.2⟩)
  have m' := (ma.2.2 _ ha).localize (Y := A ∩ (U ∩ O))
    (hu.inter ho) ⟨hxU,hxO⟩ (by rw [inter_assoc A (U ∩ O),inter_self])
  exact near_continuation ma.1 (s.trans (inter_subset_left.trans ax)) ⟨ha,hxU,hxO⟩ m'
    hx (by rw [p x ⟨ha,hxO⟩]; exact hy) a sm m

/-- The continuation on X locally identifies both smooth marked surfaces.
The side does not have to be compact and the embedding can be local. -/
theorem continue_pair (ma : ManifoldDim 4 A) (ax : A ⊆ X)
    (cc : IsCompact C) (ca : C ⊆ A) (cx : C ⊆ int4 X)
    (cy : MapsTo f C (int4 Y))
    (h : ∀ x ∈ C, ∃ U : Region, IsOpen U ∧ x ∈ U ∧ IsEmb f (A ∩ U) Y)
    (ct : IsClosed T) (tx : T ⊆ X) (jy : J ⊆ Y)
    (s : ∀ x ∈ C ∩ T, Straight X A T x)
    (cj : MapsTo f (C ∩ T) (inside 2 J))
    (m : ∀ x ∈ C ∩ T, ∀ᶠ y in 𝓝[A ∩ T] x, f y ∈ J) :
    ∃ F : V → V, ∀ x ∈ C, NearDiff F X Y x ∧ F =ᶠ[𝓝[A] x] f ∧
      (x ∈ T → NearDiff F T J x) := by
  have loc (x) (hx : x ∈ C) : ∃ U : Region, IsOpen U ∧ x ∈ U ∧
      ∃ p : V → V, ContDiffOn ℝ ∞ p U ∧ EqOn p f (A ∩ U) := by
    obtain ⟨U,hu,hxU,e⟩ := h x hx
    obtain ⟨W,hw,hxW,p,hp,ep⟩ := e.smooth x ⟨ca hx,hxU⟩
    exact ⟨_,hu.inter hw,⟨hxU,hxW⟩,p,hp.mono inter_subset_right,
      fun _ hy => (ep ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩).symm⟩
  obtain ⟨g,hg,eg⟩ := ambient_extension cc loc
  have e : EqOn g f C := fun x hx => mem_of_mem_nhdsWithin (ca hx) (eg x hx)
  obtain ⟨q,hq,fix,p⟩ := compact_retract ((cc.inter_right ct).image hg.continuous)
    (show g '' (C ∩ T) ⊆ inside 2 J by
      rw [image_congr (e.mono inter_subset_left)]; exact cj.image_subset)
  have agree (x) (hx : x ∈ C ∩ T) : q ∘ g =ᶠ[𝓝[A ∩ T] x] g := by
    filter_upwards [(eg x hx.1).filter_mono (nhdsWithin_mono _ inter_subset_left),
      m x hx] with y hy hm using fix (hy.symm ▸ hm)
  obtain ⟨G,hG,a,t⟩ := simultaneous cc ct ax tx s hg (hq.comp hg) agree
  have ea (x) (hx : x ∈ C) := (a x hx).trans (eg x hx)
  have b : EqOn G f C := fun x hx => mem_of_mem_nhdsWithin (ca hx) (ea x hx)
  obtain ⟨r,hr,idY,pr⟩ := compact_retract (cc.image hG.continuous)
    (show G '' C ⊆ int4 Y by rw [image_congr b]; exact cy.image_subset)
  refine ⟨r ∘ G,fun x hx => ?_⟩
  have u : r ∘ G =ᶠ[𝓝[A] x] f := by
    obtain ⟨U,hu,hxU,d⟩ := h x hx
    filter_upwards [self_mem_nhdsWithin,ea x hx,
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU)] with y hy ey hyU
    exact (congrArg r ey).trans (idY (d.maps ⟨hy,hyU⟩))
  have d := continued_near ma ax (ca hx) (cx hx) (cy hx) (h x hx) (hr.comp hG)
    (hG.continuous.continuousAt (pr _ (mem_image_of_mem G hx))) u
  refine ⟨d,u,fun hxT => ?_⟩
  obtain ⟨_,_,_,⟨U,W,hu,hw,hxU,e⟩,_⟩ := s x ⟨hx,hxT⟩
  have ix : x ∈ inside 2 T := ⟨hxT,U,W,hu,hw,hxU.2,_,e⟩
  have iy : (r ∘ G) x ∈ inside 2 J := by
    rw [mem_of_mem_nhdsWithin (ca hx) u]
    exact cj ⟨hx,hxT⟩
  refine restricted_near d tx ix iy ?_
  have z := hg.continuous.continuousAt (p _ (mem_image_of_mem g ⟨hx,hxT⟩))
  filter_upwards [t x ⟨hx,hxT⟩,mem_nhdsWithin_of_mem_nhds z] with y hy hz
  have k : G y ∈ J := hy.symm ▸ (show (q ∘ g) y ∈ J from hz)
  rw [comp_apply,idY (jy k)]
  exact k

end Brunnian.Pairs
