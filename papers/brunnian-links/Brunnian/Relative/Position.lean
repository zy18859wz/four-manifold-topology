module

public import Brunnian.Relative.DiskLink
public import Brunnian.Satellite.Orientation

/-!
# Locating the companion by an ambient isotopy

One reflection normal to all parallel slices fixes every sphere pointwise.
We can therefore use either sign of the disk theorem without changing the
input disks or the chart of the double.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo
open scoped ContDiff

namespace Align

def flip (x : V) := pt (x 0) (-(x 1)) (x 2) (x 3) (x 4)
def swap (x : V) := pt (x 1) (x 0) (x 2) (x 3) 0

theorem swap_sq (x : V) : r (swap x) = r x := by
  rw [r,r,sq4,sq4]
  change x 1 ^ 2 + x 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = _
  rw [add_comm (x 1 ^ 2)]

theorem swap_diff : IsDiff swap (disk 4) (disk 4) := by
  have smooth : ContDiff ℝ ∞ swap := by
    rw [← contDiffOn_univ]
    apply smooth_pt <;> fun_prop
  have m : MapsTo swap (disk 4) (disk 4) := fun x hx =>
    ⟨pt_plane4 _ _ _ _, (swap_sq x).le.trans hx.2⟩
  have sq : LeftInvOn swap swap (disk 4) := fun _ hx => unpack4 hx.1
  exact ⟨⟨m,.of_contDiff smooth,swap,sq,.of_contDiff smooth⟩,
    fun y hy => ⟨_,m hy,sq hy⟩⟩

theorem flip_diff : IsDiff flip (sphere 4) (sphere 4) := by
  have smooth : ContDiff ℝ ∞ flip := by
    rw [← contDiffOn_univ]
    apply smooth_pt <;> fun_prop
  have m : MapsTo flip (sphere 4) (sphere 4) := by
    intro x hx
    refine ⟨pt_plane _ _ _ _ _,?_⟩
    change squareSum 0 5 (flip x) = 1
    rw [flip,sq5,neg_sq]
    exact sphere_eq hx
  have sq : LeftInvOn flip flip (sphere 4) := by
    intro y hy
    change pt (y 0) (-(-(y 1))) (y 2) (y 3) (y 4) = y
    rw [neg_neg]
    exact unpack hy.1
  exact ⟨⟨m,.of_contDiff smooth,flip,sq,.of_contDiff smooth⟩,
    fun y hy => ⟨_,m hy,sq hy⟩⟩

theorem swap_mirror (s : ℝ) (x : V) :
    below s (swap (NormalChart.mirror x)) = flip (below s (swap x)) := by
  have h : r (swap (NormalChart.mirror x)) = r (swap x) := by
    rw [swap_sq,swap_sq,r,r,sq4,sq4]
    change (-(x 0)) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = _
    rw [neg_sq]
  have he : factor s (swap (NormalChart.mirror x)) = factor s (swap x) := by
    rw [factor,factor,h]
  rw [below,he,h]
  change pt _ (factor s (swap x) * (-(x 0))) _ _ _ = _
  rw [mul_neg]
  rfl

structure Symmetry (d : V → V) : Prop where
  diff : IsDiff d (sphere 4) (sphere 4)
  inv : LeftInvOn d d (sphere 4)
  fix : ∀ s, EqOn d id (slice s)
  height : ∀ x, d x 2 = x 2
  north : MapsTo d (sphere 4 \ minus) (sphere 4 \ minus)

theorem symmetry : Symmetry flip := by
  refine ⟨flip_diff,?_,?_,fun _ => rfl,?_⟩
  · intro y hy
    change pt (y 0) (-(-(y 1))) (y 2) (y 3) (y 4) = y
    rw [neg_neg]
    exact unpack hy.1
  · intro t x hx
    unfold flip
    rw [show -(x 1) = x 1 by rw [hx.2.2,neg_zero]]
    exact unpack hx.1.1
  · intro x hx
    exact ⟨flip_diff.maps hx.1,fun h => hx.2 (minus_iff.mpr ⟨hx.1,(minus_iff.mp h).2⟩)⟩

theorem matching (signs : DiskSigns) {s : ℝ} (hs : 0 < s) (lt : s < 1)
    {g : V → V} (hg : IsEmb g (lowerBall s) (sphere 4)) :
    ∃ (H : Motion true (sphere 4) ∅) (d : V → V), Symmetry d ∧
      EqOn (H.last ∘ g) d (lowerBall s) := by
  have b := (below_diff hs lt).comp swap_diff
  have a := Partner.emb_target b.toIsEmb
    (show lowerBall s ⊆ sphere 4 from fun _ hx => hx.1)
  obtain ⟨H,e|e⟩ := signs (hg.comp b.toIsEmb) a
  · refine ⟨H,id,⟨.id _,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,mapsTo_id _⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := b.onto hy
    exact e hx
  · refine ⟨H,flip,symmetry,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := b.onto hy
    exact (e hx).trans (swap_mirror _ _)

variable {ι : Type} [Finite ι] {Δ : ι → Region} {M : Four} {K : Tubed M}
    {w : FreeGroup ι} {U : LinkData ι} {d t : V → V}

/-- Move the actual tube and transport the based meridian system by the
same diffeomorphism. The core still represents the prescribed word. -/
theorem prepare (P : AxisChoice) (c : StandardChart Δ) (h : Symmetry d)
    (hu : U.L = fun i => slice (c.t i))
    (b : FreeGroup ι ≃* U.O.π) (hb : MeridianBasis U.O U.u b)
    (ht : IsEmb t handle (int4 U.O.pts)) (hw : Represents U.O t (b w)) :
    ∃ (V' : LinkData ι) (a : FreeGroup ι ≃* V'.X.π),
      V'.L = U.L ∧ MeridianBasis V'.X V'.u a ∧ IsEmb (d ∘ t) handle (int4 V'.X.pts) ∧
        Represents V'.X (d ∘ t) (a w) := by
  have cu : Tubes cap (sphere 4) (fun i => d ∘ U.u i) := by
    refine ⟨fun i => (h.diff.on_inside 4).toIsEmb.comp (U.tubes.emb i),?_⟩
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have e := h.diff.inj (U.tubes.maps j hy) (U.tubes.maps i hx) he
    exact disjoint_left.mp (U.tubes.disjoint hij) ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  obtain ⟨V',e⟩ := link_of_tubes P.recognition.link cu
  have eq (i) : d '' U.L i = V'.L i := by rw [LinkData.L,LinkData.L,e,image_comp]
  have same : V'.L = U.L := by
    funext i
    rw [← eq i,hu,image_congr (h.fix _),image_id]
  have ho : IsDiff d U.O.pts V'.O.pts := by
    rw [U.open_eq,V'.open_eq]
    apply h.diff.sdiff U.union_sub
    rw [image_iUnion]
    exact iUnion_congr eq
  let j := Emb.ofMap U.O V'.O ho.toIsEmb
  let a := b.trans (j.equiv (j.bijective ho))
  have ba : MeridianBasis V'.O V'.u a := by
    intro i
    rw [e]
    exact (hb i).map j
  obtain ⟨W,k,ek,bk,st,rep⟩ := V'.tighten P.axis.toRebaseInputs a ba
    ((ho.on_inside 4).toIsEmb.comp ht) (hw.map j)
  exact ⟨W,k,ek.trans same,bk,st,rep⟩

theorem in_front (P : AxisChoice) (signs : DiskSigns) (c : StandardChart Δ)
    (h : Hypothesis11 K) (w : FreeGroup ι) :
    ∃ (J : Tubed M) (U D : LinkData ι) (S : Satellite J w U D)
      (H : Motion true (sphere 4) ∅),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧ InFront c S ∧ S.Positive := by
  obtain ⟨V',hV⟩ := link_of_system P.recognition.link c.unlink.system
  have un : Spanned V'.L (sphere 4) := by rw [hV]; exact c.unlink
  obtain ⟨b,hb⟩ := V'.open_basis P.recognition.link P.recognition.shapes.capFace
    (V'.standard P.recognition un).2
  obtain ⟨t,ht,rep,ins⟩ := choose_positive P c hV (b w)
  have tin : t '' handle ⊆ sphere 4 := ins.trans sdiff_subset
  obtain ⟨s,hs,lt,free⟩ := lower_buffer
    (P.recognition.std.compact.image_of_continuousOn ht.smooth.continuousOn) ins
  have sub : lowerBall s ⊆ sphere 4 \ t '' int4 handle :=
    fun _ hx => ⟨hx.1,fun he => disjoint_left.mp free hx (image_mono inside_subset he)⟩
  obtain ⟨g,hg⟩ := choose_identification P.axis K (ht.restrict Subset.rfl
    (mapsTo_iff_image_subset.mpr tin))
  have kt := K.emb.maps.image_subset.trans h.1.le
  obtain ⟨H,d,hd,eh⟩ := matching signs hs lt ((Partner.emb_target hg.toIsEmb kt).restrict sub
    (fun _ hz => kt (hg.maps (sub hz))))
  obtain ⟨U,a,eq,ba,hu,hw⟩ := prepare P c hd hV b hb ht rep
  have hd' : IsDiff d (sphere 4 \ (d ∘ t) '' int4 handle)
      (sphere 4 \ t '' int4 handle) := by
    apply hd.diff.sdiff ((image_mono inside_subset).trans
      (show (d ∘ t) '' handle ⊆ sphere 4 by
        rw [image_comp]
        exact (image_mono tin).trans hd.diff.maps.image_subset))
    rw [image_comp,image_image]
    exact (image_congr (hd.inv.mono ((image_mono inside_subset).trans tin))).trans (image_id _)
  have hh := H.diff (empty_subset _)
  obtain ⟨J,hJ,jt⟩ := h.move hh
  let f := H.last ∘ g ∘ d
  have hf : IsDiff f (sphere 4 \ (d ∘ t) '' int4 handle) (J.tube '' cap) := by
    rw [jt,image_comp H.last]
    exact (hh.restrict_image kt).comp (hg.comp hd')
  have un' : Spanned U.L (sphere 4) := by rw [eq]; exact un
  obtain ⟨D,S,st,_,sf⟩ := satellite_from P.recognition.link P.recognition.shapes.capFace h.1
    un' a ba hu hw hf
  have fix : EqOn S.f id (lowerBall s) := by
    rw [sf]
    intro x hx
    have e : d x ∈ lowerBall s := ⟨hd.diff.maps hx.1,by rw [hd.height]; exact hx.2⟩
    exact (eh e).trans (hd.inv hx.1)
  obtain ⟨W,ho,hm,hl⟩ := lower_open hs
  have src : InFront c S := by
    refine ⟨eq.trans hV,?_,W,ho,hm,fix.mono hl⟩
    rw [st,image_comp]
    exact (image_mono ins).trans hd.north.image_subset
  exact ⟨J,U,D,S,H,jt,hJ,src,_,Motion.refl true (sphere 4) ∅,
    Partner.emb_target chart_minus.toIsEmb src.lower_out,
    fun _ hx => (src.lower_fixed (chart_minus.maps hx)).symm⟩

end Align
end Brunnian.Relative
