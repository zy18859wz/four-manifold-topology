module

public import Brunnian.Geometry.SmallBall
public import Brunnian.Links.Movement
public import Brunnian.Links.Recognition

/-!
# Moving a whole family of null-homotopic axes off spanning balls

The supporting diffeomorphism is obtained in the open complement. We use
the inverse on the original spanning balls, keeping all their boundaries
fixed. The same statement will be used for the d lifted axes.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

structure AvoidanceInputs : Prop where
  link : LinkInputs
  shapes : LinkShapes
  disk : ManifoldDim 4 (disk 4)
  dimension : DimensionInputs
  smallCircles : RealizeCircles
  motion : CompactTubeMotion
  thin : Basis.ThinDisks

variable {ι κ : Type}

theorem Tubes.post_embedding {A X : Four} {H : Region} {u : ι → V → V}
    (h : Tubes H A.pts u) (D : DimensionInputs) (e : Emb A X) :
    Tubes H X.pts (fun i => e.f ∘ u i) := by
  refine ⟨fun i => (e.emb.restrict inside_subset (D.interior e)).comp (h.emb i),?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact disjoint_left.mp (h.disjoint hij) ⟨x,hx,rfl⟩
    ⟨y,hy,e.emb.inj (h.maps j hy) (h.maps i hx) he⟩

theorem LinkData.open_oriented (D : LinkData ι) (P : LinkInputs) (dim : DimensionInputs) :
    Orientable D.O.pts := by
  obtain ⟨S,hS,c,_⟩ := P.round
  have h : IsJ 0 S := ⟨c,by rw [WithHandles,hS]⟩
  have sub : D.O.pts ⊆ S.pts := D.Opts.le.trans (sdiff_subset.trans hS.ge)
  exact dim.orient (Emb.incl D.O S sub) (dim.jOriented h)

theorem LinkData.support_closed [Finite ι] (D : LinkData ι) (s : LinkShapes) :
    IsClosed (⋃ i, D.L i) := by
  have h (i : Fin 10) : IsClosed {x : V | x i = 0} :=
    isClosed_eq (continuous_apply i) continuous_const
  have c : IsCompact belt := s.capCompact.inter_right ((h 0).inter (h 1))
  exact isClosed_iUnion_of_finite fun i =>
    (c.image_of_continuousOn ((D.tubes.emb i).smooth.continuousOn.mono belt_subset_cap)).isClosed

theorem LinkData.small_tubes [Finite κ] (D : LinkData ι) (P : AvoidanceInputs)
    {W : Region} (op : IsOpen W) (hit : (W ∩ sphere 4).Nonempty)
    (free : ∀ i, Disjoint W (D.L i)) :
    ∃ v : κ → V → V, Tubes handle D.O.pts v ∧ (∀ i, Represents D.O (v i) 1) ∧
      ∀ i, v i '' handle ⊆ W := by
  obtain ⟨a,ha⟩ := small_ball (X := sphere 4) op (by rw [P.link.sphere_interior]; exact hit)
  obtain ⟨A,hA,_⟩ := disk4_body P.disk
  have hs : W ∩ sphere 4 ⊆ D.O.pts := by
    rw [D.open_eq]
    intro x hx
    refine ⟨hx.2,fun h => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (free i) hx.1 hi
  let j := Emb.ofMap A D.O (f := a) (by rw [hA]; exact Partner.emb_target ha hs)
  have ho := P.dimension.orient j (D.open_oriented P.link P.dimension)
  obtain ⟨u,hu,hr⟩ := P.smallCircles A ho (fun _ : κ => 1)
  refine ⟨_,hu.post_embedding P.dimension j,fun i => ?_,?_⟩
  · have h := (hr i).map j
    rwa [map_one] at h
  · rintro i _ ⟨z,hz,rfl⟩
    exact (ha.maps (hA.le (hu.maps i hz))).1

theorem LinkData.span_away [Finite ι] [Finite κ] (D : LinkData ι) (P : AvoidanceInputs)
    (un : Spanned D.L (sphere 4)) {u : κ → V → V} (hu : Tubes handle D.O.pts u)
    (hr : ∀ i, Represents D.O (u i) 1) :
    Spanned D.L (drill handle (sphere 4) u) := by
  obtain ⟨b,hb,bd,bL⟩ := un
  obtain ⟨S,hS,c,_⟩ := P.link.round
  obtain ⟨W,op,hit,free⟩ := P.thin S c b (by rw [hS]; exact hb)
  rw [hS] at hit
  have fa (i : ι) : Disjoint W (D.L i) := by
    rw [← bL]
    exact (free i).mono_right (image_mono (sphere_disk_subset 2))
  obtain ⟨v,hv,vr,sub⟩ := D.small_tubes (κ := κ) P op hit fa
  obtain ⟨g,C,hg,_,hc,hfix,hm⟩ := move_in_complement P.motion D.open_eq
    (D.support_closed P.shapes) hu hv hr vr
  obtain ⟨f,hf,hl,hg'⟩ := hg.inverse_exists
  have retained (i : ι) : EqOn f id (D.L i) := by
    intro x hx
    have hn : x ∉ C := fun h =>
      (D.open_eq.le (inside_subset (hc h))).2 (mem_iUnion.mpr ⟨i,hx⟩)
    have h := hl (D.subset i hx)
    rwa [hfix ⟨D.subset i hx,hn⟩] at h
  refine ⟨fun i => f ∘ b i,fun i => (hf.toIsEmb.comp (hb i)).restrict Subset.rfl ?_,?_,?_⟩
  · intro z hz
    refine mem_drill.mpr ⟨hf.maps ((hb i).maps hz),fun j h => ?_⟩
    have hw : g (f (b i z)) ∈ W :=
      sub j ((hm j).le ⟨_,image_mono inside_subset h,rfl⟩)
    rw [hg' ((hb i).maps hz)] at hw
    exact disjoint_left.mp (free i) hw ⟨z,hz,rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (bd hij) ⟨x,hx,rfl⟩ ⟨y,hy,hf.inj ((hb j).maps hy) ((hb i).maps hx) he⟩
  · intro i
    rw [image_comp,bL,image_congr (retained i),image_id]

end Brunnian
