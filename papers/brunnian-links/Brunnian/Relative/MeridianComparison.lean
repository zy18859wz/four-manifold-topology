module

public import Brunnian.Relative.Complete
public import Brunnian.Links.PeripheralEnds

/-!
# Geometric meridians of a disk link and the capped link

The first factor of a disk tube is its normal disk. Its restriction to
the first coordinate circle is an actual transverse meridian at the center
of the core disk. We compare it with a meridian defined using a possibly
unrelated tube on the capped sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative
open Set Function KnotUnits Packing

namespace MeridianComparison

variable {ι : Type} {D : LinkData ι} {a : ι → V → V} {i : ι}

theorem disk_sub {x : V} (hx : x ∈ disk 2) : x ∈ block ∧ squareSum 2 4 x = 0 := by
  have e : squareSum 2 4 x = 0 := by
    rw [← Puncture.sq_right, squareSum02]
    change x 2 ^ 2 + x 3 ^ 2 = 0
    rw [hx.1 2 (by decide),hx.1 3 (by decide)]
    norm_num
  exact ⟨⟨fun j hj => hx.1 j (by omega),hx.2,e.le.trans zero_le_one⟩,e⟩

/-- The normal unit circle over the center, in the coordinates of a disk tube. -/
theorem circle_sub : sphere 1 ⊆ block \ core := by
  intro x hx
  have hb := (disk_sub (sphere_disk_subset 1 hx)).1
  exact ⟨hb,(Puncture.del_core hb).mpr (zero_lt_one.trans_eq hx.2.symm)⟩

theorem zero_core : (0 : V) ∈ core := by
  exact ⟨⟨fun _ _ => rfl,by simp [squareSum],by simp [squareSum]⟩,rfl,rfl⟩

theorem punctured (h : DiskTubes (upper D) a) (i : ι) :
    IsEmb (a i) (block \ core) D.O.pts := by
  refine (h.emb i).restrict sdiff_subset ?_
  intro x hx
  have p := (h.emb i).maps hx.1
  rw [D.open_eq]
  refine ⟨plus_sub p,fun hm => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  obtain ⟨y,hy,he⟩ := (h.center j).ge ⟨hj,p⟩
  by_cases e : j = i
  · subst j
    exact hx.2 ((h.emb i).inj hy.1 hx.1 he ▸ hy)
  exact disjoint_left.mp (h.disjoint e) ⟨y,hy.1,he⟩ ⟨_,hx.1,rfl⟩

theorem normal_emb (h : DiskTubes (upper D) a) (i : ι) :
    IsEmb (a i) (sphere 1) D.O.pts :=
  (punctured h i).restrict circle_sub (fun _ hx => (punctured h i).maps (circle_sub hx))

/-- A section of the spherical seam over z. -/
def sectionAt (z : V) (x : V) := pair 2 x (right 2 z)

theorem section_cont (z : V) : Continuous (sectionAt z) :=
  (pair_smooth 2).continuous.comp (continuous_id.prodMk continuous_const)

theorem section_maps {z : V} (hz : z ∈ belt) :
    MapsTo (sectionAt z) (sphere 1) seam := by
  have b : right 2 z ∈ sphere 2 := (prod_cap.ge hz.1).2
  intro x hx
  apply prod_seam.le
  change left 2 (pair 2 x (right 2 z)) ∈ sphere 1 ∧ right 2 (pair 2 x (right 2 z)) ∈ sphere 2
  rw [fst_pair hx.1,snd_pair b.1 (by decide)]
  exact ⟨hx,b⟩

theorem section_zero {z : V} (hz : z ∈ belt) (x : V) :
    Radial.shrink 0 (sectionAt z x) = z := by
  change Round.scale 0 1 (pair 2 x (right 2 z)) = z
  have ee : Round.scale 0 1 (pair 2 x (right 2 z)) = pair 2 (left 2 z) (right 2 z) := by
    funext j
    by_cases g : j.val < 2
    · have q : j = 0 ∨ j = 1 := by omega
      rcases q with rfl|rfl <;> simp [Round.scale,pair,left,Partner.selectPlane,hz.2.1,hz.2.2]
    simp [Round.scale,pair,g]
  exact ee.trans (unpack _ _)

theorem section_iso {B : Body 3} {C : Body 1} (hB : B.pts = seam)
    (hC : C.pts = sphere 1) {z : V} (hz : z ∈ belt) :
    ∃ e : C.π ≃* B.π, Induces C B (sectionAt z) e.toMonoidHom := by
  obtain ⟨p,hp⟩ := projection (m := 2) (n := 3) (C := C) (D := B) (Y := sphere 2)
    (by decide) (fun _ h => (hC.le h).1) (fun _ h => h.1)
    (by rw [hC,hB,prod_seam]) SphereTopology.sphere_two
  obtain ⟨q,hq⟩ := Induces.exists_of_continuous C B (section_cont z).continuousOn
    (by rw [hC,hB]; exact section_maps hz)
  have idf : EqOn (left 2 ∘ sectionAt z) id C.pts := fun _ hx => fst_pair (hC.le hx).1
  have b := ((hp.comp hq).congr idf).bijective_of_diff (.id _)
  have bij : Bijective q := by
    refine ⟨fun _ _ e => b.1 (congrArg p e),fun y => ?_⟩
    obtain ⟨x,hx⟩ := b.2 (p y)
    exact ⟨x,p.injective hx⟩
  exact ⟨MulEquiv.ofBijective q bij,hq⟩

/-- Small parallel normal circles to the sphere, based over the center of
the disk, lie in the punctured disk tube. -/
theorem small (h : DiskTubes (upper D) a) (i : ι) :
    ∃ (z : V) (t : ℝ), z ∈ belt ∧ 0 < t ∧ t ≤ 1 ∧
      MapsTo (D.u i ∘ Radial.shrink t ∘ sectionAt z) (sphere 1) (a i '' (block \ core)) := by
  have hu := (h.center i).le ⟨0,zero_core,rfl⟩
  obtain ⟨z,hz,hz'⟩ := hu.1
  have pos : 0 < a i 0 2 := by
    apply lt_of_le_of_ne (plus_iff.mp hu.2).2
    intro e
    have b := (h.proper i 0 zero_core.1).mp (equator_iff.mpr ⟨hu.2.1,e.symm⟩)
    simp [squareSum] at b
  obtain ⟨O,ho,h0,local'⟩ := Puncture.normal_local h i (Puncture.normal_core zero_core)
  let W := O ∩ {x : V | 0 < x 2}
  have op : IsOpen W := ho.inter (isOpen_lt continuous_const (continuous_apply _))
  let F := fun p : ℝ × V => D.u i (Radial.shrink p.1 (sectionAt z p.2))
  have hc : ContinuousOn F (Times ×ˢ sphere 1) :=
    (D.tubes.emb i).smooth.continuousOn.comp
      (Radial.continuous.comp (continuous_fst.prodMk ((section_cont z).comp continuous_snd))).continuousOn
      (fun _ hh => Radial.maps hh.1 (seam_subset_cap (section_maps hz hh.2)))
  obtain ⟨U,hU,e⟩ := continuousOn_iff'.mp hc W op
  have sub : {(0:ℝ)} ×ˢ sphere 1 ⊆ U := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    have eq : F (0,x) = a i 0 := by simp only [F,section_zero hz,hz']
    exact (e.le ⟨show F (0,x) ∈ W by rw [eq]; exact ⟨h0,pos⟩,
      left_mem_Icc.mpr zero_le_one,hx⟩).1
  obtain ⟨I,V',hI,_,hi,hv,hn⟩ := generalized_tube_lemma isCompact_singleton (compact_sphere 1) hU sub
  obtain ⟨ε,hε,heps⟩ := Metric.isOpen_iff.mp hI 0 (hi (mem_singleton _))
  let t := min (ε / 2) 1
  have p : 0 < t := lt_min (by positivity) zero_lt_one
  have l : t ≤ 1 := min_le_right _ _
  have st : t ∈ I := by
    apply heps
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨z,t,hz,p,l,fun x hx => ?_⟩
  have b := D.punctured i (Radial.parallel ⟨p.le,l⟩ p (section_maps hz hx))
  have o : F (t,x) ∈ W := (e.ge (show (t,x) ∈ U ∩ (Times ×ˢ sphere 1) from
    ⟨hn ⟨st,hv hx⟩,⟨p.le,l⟩,hx⟩)).1
  obtain ⟨y,hy,eq⟩ := local' ⟨plus_iff.mpr ⟨(D.open_eq.le b).1,o.2.le⟩,o.1⟩
  refine ⟨y,⟨hy.1,fun k => ?_⟩,eq⟩
  exact (D.open_eq.le b).2 (mem_iUnion.mpr ⟨i,((h.center i).le ⟨y,k,eq⟩).1⟩)

open Tube Fibers

variable {x : V} {t : ℝ}

def targetRadius (t : ℝ) (x : V) := (1-t) * fstSq x + t

/-- Deform the punctured product onto the normal circle over its center. -/
def deform (t : ℝ) (x : V) := stretch 1 (1-t) (normal (targetRadius t x) x)

theorem radius_bounds (ht : t ∈ Times) (hx : x ∈ block \ core) :
    0 < targetRadius t x ∧ targetRadius t x ≤ 1 := by
  have h := (core_iff hx.1).mp hx.2
  have l := (block_iff.mp hx.1).2.1
  unfold targetRadius
  constructor <;> nlinarith [ht.1,ht.2]

theorem deform_maps (ht : t ∈ Times) :
    MapsTo (deform t) (block \ core) (block \ core) := by
  intro x hx
  obtain ⟨p,q⟩ := radius_bounds ht hx
  have a : fstSq (deform t x) = targetRadius t x := by
    rw [deform,first_stretch,one_pow,one_mul,first_normal p ((core_iff hx.1).mp hx.2)]
  have b : deform t x ∈ block := by
    refine block_iff.mpr ⟨stretch_plane _ _ _,a.le.trans q,?_⟩
    rw [deform,second_stretch,second_normal]
    exact (mul_le_of_le_one_right (sq_nonneg _) (block_iff.mp hx.1).2.2).trans
      (by nlinarith [ht.1,ht.2])
  exact ⟨b,(core_iff b).mpr (p.trans_eq a.symm)⟩

theorem deform_zero (hx : x ∈ block \ core) : deform 0 x = x := by
  rw [deform,targetRadius,sub_zero,one_mul,add_zero,
    normal_one hx.1.1 ((core_iff hx.1).mp hx.2),stretch_one hx.1.1]

theorem deform_end : MapsTo (deform 1) (block \ core) (sphere 1) := by
  intro z hz
  have p : targetRadius 1 z = 1 := by simp [targetRadius]
  refine ⟨?_,?_⟩
  · simp only [deform,stretch,sub_self,zero_mul]
    exact Bing.pt_plane2 _ _
  · rw [deform,p,first_eq,first_stretch,one_pow,one_mul,first_normal zero_lt_one
      ((core_iff hz.1).mp hz.2)]

theorem deform_cont :
    ContinuousOn (fun p : ℝ × V => deform p.1 p.2) (Times ×ˢ (block \ core)) := by
  have a : SmoothOn (fun p : ℝ × V => p.1) (Times ×ˢ (block \ core)) :=
    .of_contDiff contDiff_fst
  have b : SmoothOn (fun p : ℝ × V => p.2) (Times ×ˢ (block \ core)) :=
    .of_contDiff contDiff_snd
  have l := (SmoothOn.const 1).sub a
  have r : SmoothOn (fun p : ℝ × V => targetRadius p.1 p.2) (Times ×ˢ (block \ core)) :=
    (l.mul ((SmoothOn.of_contDiff first_sm).comp b (mapsTo_univ _ _))).add a
  exact (stretch_sm (SmoothOn.const 1) l (normal_sm r b
    (fun _ hz => (radius_bounds hz.1 hz.2).1)
    (fun _ hz => (core_iff hz.2.1).mp hz.2.2))).continuousOn

attribute [local irreducible] deform targetRadius

/-- Any based circle carried in the punctured product represents a power
of the class of a genuine, once-around normal circle. -/
theorem power (h : DiskTubes (upper D) a) (i : ι)
    {C : Body 1} (hC : C.pts = sphere 1) (e : Zed ≃* C.π)
    {f : V → V} {p : C.π →* D.O.π} (hf : Induces C D.O f p)
    (sub : MapsTo f C.pts (a i '' (block \ core))) :
    ∃ (y : D.O.π) (n : ℤ), Represents D.O (a i) y ∧ y ^ n = p (e zGen) := by
  have T := punctured h i
  obtain ⟨r,hr,_,kr⟩ := T.onto_image.inverse_exists
  obtain ⟨F,hF,H⟩ := hf
  have cf : ContinuousOn f C.pts := by
    exact continuousOn_iff_continuous_domRestrict.mpr
      (show Continuous (fun x : C.pts => f x.val) from
        (continuous_subtype_val.comp F.continuous).congr (fun x => hF x))
  let v := r ∘ f
  have mv : MapsTo v C.pts (block \ core) := hr.maps.comp sub
  have cv : ContinuousOn v C.pts := hr.smooth.continuousOn.comp cf sub
  let g := deform 1 ∘ v
  have mg : MapsTo g C.pts C.pts := fun _ hz => hC.ge (deform_end (mv hz))
  have cg : ContinuousOn g C.pts :=
    deform_cont.comp ((show ContinuousOn (fun _ : V => (1:ℝ)) C.pts from continuousOn_const).prodMk cv)
      (fun _ hz => ⟨right_mem_Icc.mpr zero_le_one,mv hz⟩)
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous C C cg mg
  let b := Emb.ofMap C D.O (f := a i) (by rw [hC]; exact normal_emb h i)
  have cm : MapsTo (b.f ∘ g) C.pts D.O.pts := b.emb.maps.comp mg
  let G : C(C.pts,D.O.pts) := ⟨cm.restrict _ _ _,
    (b.emb.smooth.continuousOn.comp cg mg).domRestrict.subtype_mk _⟩
  have ev (z : unitInterval × C.pts) : deform z.1.val (v z.2.val) ∈ block \ core :=
    deform_maps z.1.property (mv z.2.property)
  have hom : F.Homotopic G := by
    refine ⟨⟨⟨fun z => ⟨_,T.maps (ev z)⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      have c : Continuous (fun z : unitInterval × C.pts => (z.1.val, v z.2.val)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk (cv.domRestrict.comp continuous_snd)
      have d : Continuous (fun z : unitInterval × C.pts => deform z.1.val (v z.2.val)) :=
        deform_cont.comp_continuous c (fun z => ⟨z.1.property,mv z.2.property⟩)
      exact T.smooth.continuousOn.comp_continuous d ev
    · intro z
      apply Subtype.ext
      change a i (deform 0 (v z.val)) = (F z).val
      rw [deform_zero (mv z.property),hF]
      exact kr (sub z.property)
    · intro z
      rfl
  have hg : Induces C D.O (b.f ∘ g) p :=
    ⟨G,fun _ => rfl,H.transport
      (CategoryTheory.asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso hom.some))⟩
  obtain ⟨w,hw⟩ := (b.induced.comp hφ).conjugate hg
  obtain ⟨n,hn⟩ := cyclic_generated e (φ (e zGen))
  let l : Emb C D.O := ⟨b.f,_,b.emb,b.induced.conj w⟩
  have rep : Represents D.O (a i) (l.π (e zGen)) := ⟨C,l,e,hC,rfl,rfl⟩
  exact ⟨_,n,rep,by rw [← map_zpow,hn]; exact (hw _).symm⟩

theorem meridian_power (h : DiskTubes (upper D) a) {x : D.O.π}
    (hx : Meridian D.O (D.u i) x) :
    ∃ (y : D.O.π) (n : ℤ), Represents D.O (a i) y ∧ y ^ n = x := by
  obtain ⟨z,t,hz,hp,hl,m⟩ := small h i
  obtain ⟨B,b,e,hB,hb,eq⟩ := D.parallel_meridian i hx hp hl
  obtain ⟨C,hC,_⟩ := standard_circle_group
  obtain ⟨p,bp⟩ := section_iso hB hC hz
  have a' : Induces C D.O (D.u i ∘ Radial.shrink t ∘ sectionAt z)
      (b.π.comp p.toMonoidHom) :=
    (b.induced.comp bp).congr (fun _ h' => hb (section_maps hz (hC.le h')))
  have k := power h i hC (e.trans p.symm) a' (by rw [hC]; exact m)
  simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,eq] using k

/-- All basings and orientations of a geometric circle. -/
theorem all_normal {X : Four} {u : V → V} {x y : X.π} (h : Represents X u x) :
    Represents X u y ↔ ∃ w : X.π, Signed y (w * x * w⁻¹) := by
  constructor
  · obtain ⟨B,b,f,hB,rfl,rfl⟩ := h
    rintro ⟨A,a,e,hA,ha,rfl⟩
    let t := Emb.incl A B (hA.trans hB.symm).le
    have bt : Bijective t.π := t.bijective (by
      change IsDiff id A.pts B.pts
      rw [hA,hB]
      exact .id _)
    have eq : EqOn (b.comp t).f a.f A.pts := fun _ _ => (congrFun ha _).symm
    obtain ⟨w,hw⟩ := ((b.comp t).induced.congr eq).conjugate a.induced
    refine ⟨w,?_⟩
    rw [hw]
    exact ((cyclic_sign (e.trans (t.equiv bt)) f).map b.π).map (MulAut.conj w)
  · rintro ⟨w,e|e⟩
    · rw [e]; exact h.conj w
    · rw [e]; exact (h.conj w).inv

/-- A primitive capped meridian cannot be a multiple winding of the normal
circle in the disk tube. This comparison then holds for every basing. -/
theorem of_character (h : DiskTubes (upper D) a) {x : D.O.π}
    (hx : Meridian D.O (D.u i) x) (χ : D.O.π →* Zed) (one : χ x = zGen)
    (y : D.O.π) :
    Meridian D.O (D.u i) y ↔ Represents D.O (a i) y := by
  obtain ⟨v,n,hv,eq⟩ := meridian_power h hx
  have k := congrArg χ eq
  rw [map_zpow,one] at k
  have he : (χ v).toAdd * n = 1 :=
    (Int.toAdd_zpow (χ v) n).symm.trans (congrArg Multiplicative.toAdd k)
  have hn : n ∣ 1 := ⟨_,he.symm.trans (mul_comm _ _)⟩
  have h' : Represents D.O (a i) x := by
    rw [← eq]
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl|rfl
    · rwa [zpow_one]
    · rw [zpow_neg_one]; exact hv.inv
  rw [PeripheralEnds.all_meridians hx,all_normal h']

end MeridianComparison

variable {ι : Type} {D : LinkData ι} {a : ι → V → V}

/-- The normal disk itself is smooth and lies strictly inside the hemisphere.
It meets exactly the chosen component and does so only at its center.
Its bounding circle lies in the sharp disk exterior. -/
theorem DiskTubes.normal_disk {L : ι → Region} (h : DiskTubes L a) (i : ι) :
    IsEmb (a i) (disk 2) (int4 plus) ∧
      (∀ x ∈ disk 2, ∀ j, a i x ∈ L j ↔ j = i ∧ x = 0) ∧
      a i '' sphere 1 ⊆ raw a := by
  have sub : disk 2 ⊆ block := fun _ hx => (MeridianComparison.disk_sub hx).1
  refine ⟨(h.emb i).restrict sub ?_,?_,?_⟩
  · intro x hx
    have hp := (h.emb i).maps (sub hx)
    rw [inside_plus standard_disks]
    refine ⟨plus_sub hp,fun hm => ?_⟩
    exact zero_ne_one ((MeridianComparison.disk_sub hx).2.symm.trans
      ((h.proper i x (sub hx)).mp ⟨hp,hm⟩))
  · intro x hx j
    constructor
    · intro m
      obtain ⟨y,hy,he⟩ := (h.center j).ge m
      have e : j = i := by
        by_contra hn
        exact disjoint_left.mp (h.disjoint hn) ⟨_,hy.1,he⟩ ⟨_,sub hx,rfl⟩
      subst j
      have hyx := (h.emb i).inj hy.1 (sub hx) he
      subst y
      refine ⟨rfl,?_⟩
      funext l
      by_cases b : 2 ≤ l.val
      · exact hx.1 l b
      have q : l = 0 ∨ l = 1 := by omega
      rcases q with rfl|rfl
      · exact hy.2.1
      · exact hy.2.2
    · rintro ⟨rfl,rfl⟩
      exact (h.center _).le ⟨0,MeridianComparison.zero_core,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := (MeridianComparison.circle_sub hx).1
    refine ⟨(h.emb i).maps hx',fun hm => ?_⟩
    obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp hm
    by_cases e : j = i
    · subst j
      have eq := (h.emb i).inj hy.1 hx' he
      subst y
      exact hy.2.ne hx.2
    exact disjoint_left.mp (h.disjoint e) ⟨_,hy.1,he⟩ ⟨_,hx',rfl⟩

/-- The transported peripheral system of a capped link with a meridian basis
equals the one defined by the literal normal circles in any disk tubes of
the upper half. These tubes need have no compatibility with the cap tubes. -/
theorem DiskTubes.meridian_iff (h : DiskTubes (upper D) a)
    {b : FreeGroup ι ≃* D.O.π} (hb : MeridianBasis D.O D.u b) (i : ι) (x : D.O.π) :
    Meridian D.O (D.u i) x ↔ Represents D.O (a i) x := by
  let χ := (FreeGroup.lift (fun _ : ι => zGen)).comp b.symm.toMonoidHom
  exact MeridianComparison.of_character h (hb i) χ (by simp [χ]) x

/-- Test disk meridians by the actual disk-complement inclusion. The proof
uses either orientation and arbitrary independent paths for the circles. -/
theorem DiskTubes.inclusion_iff (h : DiskTubes (upper D) a)
    {b : FreeGroup ι ≃* D.O.π} (hb : MeridianBasis D.O D.u b)
    {B Z : Four} (hB : B.pts = plus \ ⋃ i, upper D i)
    (k : Emb B D.O) (hk : k.f = id) (bk : Bijective k.π)
    (s : Emb Z B) (hs : s.f = id) (j : Emb Z D.O) (hj : j.f = id)
    (i : ι) (x : Z.π) :
    Meridian D.O (D.u i) (j.π x) ↔ Represents B (a i) (s.π x) := by
  rw [h.meridian_iff hb]
  have eq : EqOn j.f (k.comp s).f Z.pts := by
    change EqOn j.f (k.f ∘ s.f) _
    rw [hj,hk,hs,id_comp]
    exact fun _ _ => rfl
  have sub : MapsTo (a i) (sphere 1) B.pts := by
    rw [hB,upper_complement]
    exact fun _ hx => ⟨(h.emb i).maps (MeridianComparison.circle_sub hx).1,
      (MeridianComparison.normal_emb h i).maps hx⟩
  constructor
  · intro r
    obtain ⟨w,hw⟩ := (j.induced.congr eq).conjugate (k.comp s).induced
    have p : Represents D.O (a i) ((k.comp s).π x) := by rw [hw]; exact r.conj w
    have v := Basis.through_puncture k hk bk p sub
    change Represents B _ ((k.equiv bk).symm ((k.equiv bk) (s.π x))) at v
    rwa [MulEquiv.symm_apply_apply] at v
  · intro r
    obtain ⟨w,hw⟩ := ((k.comp s).induced.congr eq.symm).conjugate j.induced
    have v := r.map k
    rw [hk,id_comp] at v
    rw [hw]
    exact v.conj w

variable {m : ℕ} {p : Fin m → ℕ} {Z B : Four} {D : LinkData (Fin m)}

/-- An exact disk spectrum stated in disk coordinates alone. The common
basis works for every system of product tubes, regardless of the rounding.
A different basing of the inclusion or any individual normal circle can
be used when reading the formula. -/
structure DiskNormalFormula (L : Fin m → Region) (B Z : Four) (p : Fin m → ℕ) : Prop where
  model : B.pts = plus \ ⋃ i, L i
  tubes : ∃ a, DiskTubes L a
  basis : ∃ (s : Emb Z B) (b : FreeGroup (Fin m) ≃* Z.π),
    s.f = id ∧ Bijective s.π ∧ ExactSpectrum Z b p ∧
      ∀ a, DiskTubes L a → ∀ i, Represents B (a i) (s.π (b (FreeGroup.of i)))
  formula : ∀ (s : Emb Z B), s.f = id → Bijective s.π →
    ∀ a, DiskTubes L a → ∀ μ : Fin m → Z.π, (∀ i, Represents B (a i) (s.π (μ i))) →
      cyclicSurgery Z = divisorPairs (fun i => Group.Abelianization.of (μ i)) p

theorem Display.disk_normal_formula (d : Display Z D p) (sz : Z.pts ⊆ plus)
    (tubes : ∃ a, DiskTubes (upper D) a)
    (hB : B.pts = plus \ ⋃ i, upper D i)
    (k : Emb B D.O) (hk : k.f = id) (bk : Bijective k.π) :
    DiskNormalFormula (upper D) B Z p := by
  obtain ⟨j,b,hj,bj,hx,me⟩ := d.marked
  have h : MeridianBasis D.O D.u (b.trans (j.equiv bj)) := me
  have sub : MapsTo j.f Z.pts B.pts := by
    rw [hB,upper_complement]
    exact fun x u => ⟨(congrFun hj x).symm ▸ sz u,j.emb.maps u⟩
  obtain ⟨s,hs,bs⟩ := j.factor_bijective bj k hk bk sub
  have si := hs.trans hj
  refine ⟨hB,tubes,⟨s,b,si,bs,hx,fun a ha i =>
    (ha.inclusion_iff h hB k hk bk s si j hj i _).mp (me i)⟩,?_⟩
  intro v hv _ a ha μ hμ
  exact d.formula j hj bj μ fun i =>
    (ha.inclusion_iff h hB k hk bk v hv j hj i _).mpr (hμ i)

namespace Uniform
variable {Δ : Fin m → Region} {c : StandardChart Δ} {T : Pattern c}
    {M : Four} {K J : Tubed M} {H : Motion true (sphere 4) ∅}
    {E : LinkData (Fin m)}
    {S : Satellite J (axisWord p) T.U D} {R : Satellite K (axisWord p) T.U E}

/-- The original marking of the axis, fixed before choosing the word,
is a basis of genuine normal circles in the starting disk complement. -/
theorem Pattern.normal_axis_basis (T : Pattern c) (P : AxisChoice) :
    ∃ (B : Four) (s : Emb T.A B), B.pts = plus \ ⋃ i, displayed c.chart Δ i ∧
      s.f = id ∧ Bijective s.π ∧ DiskTubes (displayed c.chart Δ) T.u ∧
      ∀ a, DiskTubes (displayed c.chart Δ) a →
        ∀ i, Represents B (a i) (s.π (T.a (FreeGroup.of i))) := by
  have f : (fun i => front (c.t i)) = upper T.U := by
    funext i
    rw [upper,T.source]
    rfl
  have e : displayed c.chart Δ = upper T.U := (funext c.image).trans f
  rw [e]
  obtain ⟨B,k,hB,_,hk,bk⟩ := front_group P c.positive T.source
  rw [← removed_front,f] at hB
  obtain ⟨j,hj,bj,me⟩ := T.original_basis P
  have h : MeridianBasis T.U.O T.U.u (T.a.trans (j.equiv bj)) := me
  have sz : T.A.pts ⊆ plus := T.rounding.subset.trans sdiff_subset
  have sub : MapsTo j.f T.A.pts B.pts := by
    rw [hB,upper_complement]
    exact fun x u => ⟨(congrFun hj x).symm ▸ sz u,j.emb.maps u⟩
  obtain ⟨s,hs,bs⟩ := j.factor_bijective bj k hk bk sub
  have si := hs.trans hj
  exact ⟨B,s,hB,si,bs,f ▸ T.tubes,fun a ha i =>
    (ha.inclusion_iff h hB k hk bk s si j hj i _).mp (me i)⟩

/-- The exterior and all pointed models of its interior admit a formula
read solely in the meridians of the actual disks. -/
theorem DoubleMember.normal_formulas (f : DoubleMember T H p Z S R) (P : AxisChoice) :
    ∃ B : Four, DiskNormalFormula (displayed c.chart (c.cut D)) B Z p ∧
      ∀ I : Four, I.pts = int4 Z.pts →
        DiskNormalFormula (displayed c.chart (c.cut D)) B I p := by
  have e : displayed c.chart (c.cut D) = upper D := funext (c.cut_image D)
  rw [e]
  obtain ⟨g,hg,_⟩ := f.replacement.replacement
  obtain ⟨B,k,hB,_,hk,bk,_⟩ := f.replacement.position.positive_group P hg
  have sz : Z.pts ⊆ plus := f.replacement.rounding.subset.trans sdiff_subset
  have ht : ∃ a, DiskTubes (upper D) a := ⟨_,f.replacement.coordinates⟩
  refine ⟨B,f.moved.spectra.compact.disk_normal_formula sz ht hB k hk bk,?_⟩
  intro I hi
  exact (f.moved.spectra.interior hi).disk_normal_formula
    (hi.le.trans (inside_subset.trans sz)) ht hB k hk bk

end Uniform
end Brunnian.Relative
