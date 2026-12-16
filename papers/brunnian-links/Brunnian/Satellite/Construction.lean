module

public import Brunnian.Satellite.Definition
public import Brunnian.Links.Rebase
public import Brunnian.Cyclic.Motion
public import Brunnian.Units.SphereUnit

/-!
# Constructing the satellite, with a relative version

Every axis has standard compact exterior in the ambient sphere. For a
relative construction a postcomposition can be chosen to make the
identification exactly the identity on a prescribed embedded four-ball.
This moves the companion by the same ambient diffeomorphism.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

structure AxisInputs : Prop extends RebaseInputs where
  product : ProductInputs
  motion : MotionInputs

variable {ι : Type} {U : LinkData ι} {M : Four} {K : Tubed M}
    {t f : V → V} {w : FreeGroup ι}

theorem tube_core_trivial (P : AxisInputs) {S : Four} (hs : Subsingleton S.π)
    (ht : IsEmb t handle S.pts) : Represents S t 1 := by
  obtain ⟨H,hH⟩ := P.std.model
  obtain ⟨e⟩ := (P.std.seamIso hH).cyclic P.product
  let j := Emb.ofMap H S (f := t) (by rw [hH]; exact ht)
  exact TubeWord.represents ⟨H,j,e,hH,rfl,hs.elim _ _⟩ P.shapes.circle

theorem axis_exterior (P : AxisInputs) (ht : IsEmb t handle (sphere 4)) :
    Diffeomorphic (sphere 4 \ t '' int4 handle) cap := by
  obtain ⟨S,hS,c,sc⟩ := P.link.round
  have a : IsEmb t handle S.pts := by rw [hS]; exact ht
  have b : IsEmb Round.h handle S.pts := by rw [hS]; exact Round.h_emb
  have hi : int4 S.pts = S.pts := Body.int_eq_of_closed c
  obtain ⟨g,hg,he,_⟩ := P.motion.move (by rw [hi]; exact a) (by rw [hi]; exact b)
    (tube_core_trivial P sc a) (tube_core_trivial P sc b)
  rw [hS] at hg
  have hh := hg.toIsEmb.on_image ht.maps.image_subset he
  have him : g '' (t '' int4 handle) = Round.h '' int4 handle := by
    rw [ht.onto_image.image_inside 4,Round.h_emb.onto_image.image_inside 4]
    exact hh.image_inside 4
  exact Diffeomorphic.trans
    ⟨g,hg.sdiff ((image_mono inside_subset).trans ht.maps.image_subset) him⟩
    (Diffeomorphic.symm ⟨Round.k,Round.cap_cut P.std⟩)

theorem choose_identification (P : AxisInputs) (K : Tubed M)
    (ht : IsEmb t handle (sphere 4)) :
    ∃ f, IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap) :=
  (axis_exterior P ht).trans ⟨K.tube,K.emb.onto_image⟩

theorem pattern_avoids (face : bd4 cap = seam) (ht : IsEmb t handle (int4 U.X.pts))
    (i : ι) : U.u i '' cap ⊆ sphere 4 \ t '' int4 handle :=
  fun _ hx => ⟨(U.tubes.maps i).image_subset hx,
    fun hy => disjoint_left.mp (U.tube_outside face i) hx
      (ht.maps.image_subset (image_mono inside_subset hy))⟩

theorem satellite_tubes (P : LinkInputs) (face : bd4 cap = seam) (hM : M.pts = sphere 4)
    (ht : IsEmb t handle (int4 U.X.pts))
    (hf : IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap)) :
    Tubes cap (sphere 4) (fun i => f ∘ U.u i) := by
  have d := Partner.emb_target hf.toIsEmb (K.emb.maps.image_subset.trans
    (hM.le.trans P.sphere_interior.ge))
  have a := pattern_avoids face ht
  refine ⟨fun i => d.comp ((U.tubes.emb i).restrict Subset.rfl (mapsTo_iff_image_subset.mpr
    (a i))),fun i j hij => disjoint_left.mpr ?_⟩
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
  exact disjoint_left.mp (U.tubes.disjoint hij) ⟨z,hz,rfl⟩
    ⟨y,hy,hf.inj (a j ⟨y,hy,rfl⟩) (a i ⟨z,hz,rfl⟩) he⟩

theorem satellite_from [Finite ι] (P : LinkInputs) (face : bd4 cap = seam)
    (hM : M.pts = sphere 4) (un : Spanned U.L (sphere 4))
    (b : FreeGroup ι ≃* U.X.π) (hb : MeridianBasis U.X U.u b)
    (ht : IsEmb t handle (int4 U.X.pts)) (hw : Represents U.X t (b w))
    (hf : IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap)) :
    ∃ (D : LinkData ι) (S : Satellite K w U D), S.t = t ∧ S.b = b ∧ S.f = f := by
  obtain ⟨D,hD⟩ := link_of_tubes P (satellite_tubes P face hM ht hf)
  exact ⟨D,⟨hM,un,b,hb,t,ht,hw,f,hf,congrFun hD⟩,rfl,rfl,rfl⟩

theorem satellite_exists [Finite ι] (P : AxisInputs) (dim : DimensionInputs)
    (realize : RealizeCircles) (K : Tubed M) (hM : M.pts = sphere 4)
    (un : Spanned U.L (sphere 4)) (b : FreeGroup ι ≃* U.X.π)
    (hb : MeridianBasis U.X U.u b) (w : FreeGroup ι) :
    ∃ (D : LinkData ι) (S : Satellite K w U D), S.b = b := by
  obtain ⟨a,ha,hw⟩ := realize_one realize (U.oriented P.link dim) (b w)
  obtain ⟨g,hg⟩ := choose_identification P K
    (Partner.emb_target (Partner.emb_region ha) U.exterior_sub)
  obtain ⟨D,S,_,he,_⟩ := satellite_from P.link P.shapes.capFace hM un b hb ha hw hg
  exact ⟨D,S,he⟩

theorem Hypothesis11.move (h : Hypothesis11 K) {d : V → V}
    (hd : IsDiff d (sphere 4) (sphere 4)) :
    ∃ J : Tubed M, Hypothesis11 J ∧ J.tube = d ∘ K.tube := by
  have hm : IsDiff d M.pts M.pts := by rw [h.1]; exact hd
  have he := hm.restrict_image K.exterior_subset
  obtain ⟨E,hE⟩ := Partner.model_image he
  have hde : IsDiff d K.ext.pts E.pts := by rw [hE]; exact he
  have hp : E.pts = M.pts \ (d ∘ K.tube) '' int4 cap := by
    rw [hE,K.extPts,hm.inj.image_sdiff_subset
      ((image_mono inside_subset).trans K.emb.maps.image_subset),hm.image,image_comp]
  have c : E.Compact := by
    rw [Body.Compact,hE]
    exact K.compact.image_of_continuousOn he.smooth.continuousOn
  have hb : bd4 E.pts = (d ∘ K.tube) '' seam := by
    rw [← show d '' bd4 K.ext.pts = bd4 E.pts from hde.image_edge 4,K.boundary,image_comp]
  obtain ⟨e,_⟩ := Induces.of_diff K.ext E hde
  refine ⟨⟨_,hm.toIsEmb.comp K.emb,E,hp,c,hb⟩,
    ⟨h.1,⟨e.symm.trans h.2.1.some⟩,?_⟩,rfl⟩
  exact fun g => h.2.2 (Diffeomorphic.trans ⟨d,hde.on_inside 4⟩ g)

theorem satellite_fixed [Finite ι] (P : AxisInputs) (disks : SphereDisks)
    (h : Hypothesis11 K) (un : Spanned U.L (sphere 4))
    (b : FreeGroup ι ≃* U.X.π) (hb : MeridianBasis U.X U.u b)
    (ht : IsEmb t handle (int4 U.X.pts)) (hw : Represents U.X t (b w))
    {A : Region} (hA : A ⊆ sphere 4) (ball : Diffeomorphic (disk 4) A)
    (free : Disjoint A (t '' handle)) :
    ∃ (J : Tubed M) (D : LinkData ι) (S : Satellite J w U D),
      Hypothesis11 J ∧ S.t = t ∧ S.b = b ∧ EqOn S.f id A := by
  obtain ⟨g,hg⟩ := choose_identification P K
    (Partner.emb_target (Partner.emb_region ht) U.exterior_sub)
  obtain ⟨a,ha⟩ := ball
  have hs : A ⊆ sphere 4 \ t '' int4 handle :=
    fun _ hx => ⟨hA hx,fun he => disjoint_left.mp free hx (image_mono inside_subset he)⟩
  have hgs := Partner.emb_target hg.toIsEmb (K.emb.maps.image_subset.trans h.1.le)
  obtain ⟨d,hd,he⟩ := disks.matchDisk (hgs.comp (Partner.emb_target ha.toIsEmb hs))
    (Partner.emb_target ha.toIsEmb hA)
  obtain ⟨J,hJ,htJ⟩ := h.move hd
  have hf : IsDiff (d ∘ g) (sphere 4 \ t '' int4 handle) (J.tube '' cap) := by
    rw [htJ,image_comp]
    exact (hd.restrict_image (K.emb.maps.image_subset.trans h.1.le)).comp hg
  obtain ⟨D,S,st,sb,sf⟩ := satellite_from P.link P.shapes.capFace h.1 un b hb ht hw hf
  refine ⟨J,D,S,hJ,st,sb,?_⟩
  rw [sf]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := ha.onto hx
  exact he hz

end Brunnian
