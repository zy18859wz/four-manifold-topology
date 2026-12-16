module

public import Brunnian.Relative.Markings
public import Brunnian.Relative.Complement
public import Brunnian.Background.Disks

/-!
# A single marked pattern for every relative satellite

Choose the compact standard disk exterior first, then spherical tubes
away from it. A collar push confines representatives of all words to one
compact subset of the positive interior. One enlarged lower ball and
one isotopy moving the original companion therefore work for all words.
Sign changes are performed inside cap coordinates, preserving the given
axis and based meridian system.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Uniform

open Set Function KnotUnits Stereo

theorem small_inside (face : bd4 cap = seam) :
    IsEmb NormalChart.small (disk 4) (int4 cap) := by
  refine NormalChart.small_emb.restrict Subset.rfl ?_
  intro x hx
  by_contra h
  have e := (face.le ⟨NormalChart.small_emb.maps hx,h⟩).2.1
  rw [squareSum02] at e
  change (x 0/2)^2 + (x 1/2)^2 = 1 at e
  have q := hx.2
  rw [sq4] at q
  nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]

/-- On the cap we can choose either sign of the small reference disk,
since an actual diffeomorphism of the cap reverses its first diameter. -/
theorem normalize_cap (P : Disks.Parametrized) (face : bd4 cap = seam)
    {a : V → V} (ha : IsEmb a (disk 4) (int4 cap)) :
    ∃ r, IsDiff r cap cap ∧ EqOn (r ∘ a) NormalChart.small (disk 4) := by
  obtain ⟨X,hX⟩ := model_cap
  have h := P (X := X) (k := 4) (by decide) (by decide) le_rfl isOpen_univ
  rw [inter_univ] at h
  have p := h X.connected_inside (ι := Unit) (a := fun _ => a)
    (b := fun _ => NormalChart.small)
  rw [hX] at p
  obtain ⟨C,_,_,H,e⟩ := p (Disks.system_one ha) (Disks.system_one (small_inside face))
  have d := H.diff sdiff_subset
  rcases e () with k|⟨_,_,k⟩
  · exact ⟨H.last,d,k⟩
  refine ⟨_,NormalChart.mirror_cap.comp d,fun x hx => ?_⟩
  change NormalChart.mirror ((H.last ∘ a) x) = NormalChart.small x
  rw [k hx,comp_apply,NormalChart.equivariant,NormalChart.mirror_sq]

variable {M : Four} {K J : Tubed M} {s : ℝ}

/-- The fixed target disk in the companion tube. -/
def MatchesBall (J : Tubed M) (s : ℝ) : Prop :=
  ∃ d, IsDiff d cap cap ∧ EqOn (J.tube ∘ d ∘ NormalChart.small) (below s) (disk 4)

theorem set_companion (signs : DiskSigns) (h : Hypothesis11 K)
    (hs : 0 < s) (lt : s < 1) :
    ∃ (J : Tubed M) (H : Motion true (sphere 4) ∅),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧ MatchesBall J s := by
  have a := (Partner.emb_target K.emb h.1.le).comp NormalChart.small_emb
  have b := Partner.emb_target (below_diff hs lt).toIsEmb
    (show lowerBall s ⊆ sphere 4 from fun _ hx => hx.1)
  obtain ⟨H,he⟩ := signs a b
  obtain ⟨J,hJ,hk⟩ := h.move (H.diff (empty_subset _))
  refine ⟨J,H,hk,hJ,?_⟩
  rcases he with e|e
  · exact ⟨id,.id _,by rw [hk]; exact e⟩
  refine ⟨_,NormalChart.mirror_cap,fun x hx => ?_⟩
  have hm : NormalChart.mirror x ∈ disk 4 := by
    refine ⟨fun i hi => ?_,?_⟩
    · simp [NormalChart.mirror,show i ≠ 0 by omega,hx.1 i hi]
    simpa [sq4,NormalChart.mirror] using hx.2
  rw [hk,comp_apply,comp_apply,comp_apply,NormalChart.equivariant]
  have f : H.last (K.tube (NormalChart.small (NormalChart.mirror x))) =
      below s (NormalChart.mirror (NormalChart.mirror x)) := e hm
  rw [NormalChart.mirror_sq] at f
  exact f

theorem identify (R : AxisChoice) (P : Disks.Parametrized)
    (hs : 0 < s) (lt : s < 1) (fit : MatchesBall J s)
    {t : V → V} (ht : IsEmb t handle (sphere 4)) (free : Disjoint (lowerBall s) (t '' handle)) :
    ∃ f, IsDiff f (sphere 4 \ t '' int4 handle) (J.tube '' cap) ∧
      EqOn f id (lowerBall s) := by
  obtain ⟨d,hd,hb⟩ := fit
  obtain ⟨g,hg⟩ := axis_exterior R.axis ht
  have sub : lowerBall s ⊆ int4 (sphere 4 \ t '' int4 handle) := by
    have hc := R.recognition.std.compact.image_of_continuousOn ht.smooth.continuousOn
    intro x hx
    apply Partner.inside_of_agree (R.recognition.link.sphere_interior.ge hx.1)
      hc.isClosed.isOpen_compl (disjoint_left.mp free hx)
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun b => h.2 (image_mono inside_subset b)⟩,h.2⟩⟩
  have a := (hg.on_inside 4).toIsEmb.comp (Partner.emb_target (below_diff hs lt).toIsEmb sub)
  obtain ⟨r,hr,e⟩ := normalize_cap P R.recognition.shapes.capFace a
  refine ⟨_,J.emb.onto_image.comp (hd.comp (hr.comp hg)),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (below_diff hs lt).onto hy
  exact (congrArg (J.tube ∘ d) (e hx)).trans (hb hx)

variable {ι : Type} {Δ : ι → Region} {c : StandardChart Δ}
    {u : ι → V → V} {U : LinkData ι} {A : Four}

/-- Points of the normal boundary of each product block are limits of
points in the open normal disk. -/
theorem normal_limit {z : V} (hz : z ∈ block) {W : Region} (hw : IsOpen W) (zw : z ∈ W) :
    ∃ y ∈ W, y ∈ normalOpen := by
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have hc : Continuous (fun r : ℝ => r • z) := by fun_prop
  obtain ⟨r,hr,hr'⟩ := mem_closure_iff.mp h1 _ (hw.preimage hc) (by simpa using zw)
  have sq : r ^ 2 < 1 := by nlinarith [hr'.1,hr'.2]
  have b {a k : ℕ} (h : squareSum a k z ≤ 1) : squareSum a k (r • z) < 1 := by
    rw [squareSum_smul]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_lt (by rw [mul_one]; exact sq)
  exact ⟨r • z,hr,⟨plane_smul hz.1 _,(b hz.2.1).le,(b hz.2.2).le⟩,b hz.2.1⟩

theorem inside_disjoint {L : ι → Region} (h : DiskTubes L u) (sub : A.pts ⊆ raw u)
    (i : ι) : Disjoint (int4 A.pts) (u i '' block) := by
  have mp : ManifoldDim 4 plus :=
    chart_plus.manifoldDim (manifold_disk (by decide) (by decide))
  apply disjoint_left.mpr
  rintro _ hx ⟨z,hz,rfl⟩
  obtain ⟨O,ho,zo,_,inv⟩ := Partner.local_inside (sub.trans sdiff_subset) mp hx
  obtain ⟨W,hw,zw,m⟩ := Partner.preimage_open_at (h.emb i).smooth.continuousOn hz ho zo
  obtain ⟨y,yw,hy⟩ := normal_limit hz hw zw
  have g := inv ⟨(h.emb i).maps hy.1,m ⟨hy.1,yw⟩⟩
  exact (sub g.1).2 (mem_iUnion.mpr ⟨i,y,hy,rfl⟩)

variable [Finite ι]

theorem surround (R : AxisChoice) (c : StandardChart Δ)
    (h : DiskTubes (fun i => front (c.t i)) u) :
    ∃ U : LinkData ι, U.L = (fun i => slice (c.t i)) ∧
      raw u ⊆ int4 U.X.pts ∧ ∀ i, Disjoint (U.u i '' cap) (raw u) := by
  obtain ⟨V,hV⟩ := link_of_system R.recognition.link c.unlink.system
  have free (i : ι) : Disjoint (V.u i '' belt) (raw u) := by
    change Disjoint (V.L i) _
    rw [hV]
    apply disjoint_left.mpr
    intro x hx hraw
    have g : x ∈ front (c.t i) := ⟨hx,hraw.1⟩
    have m := (h.center i).ge g
    exact hraw.2 (mem_iUnion.mpr ⟨i,image_mono Puncture.normal_core m⟩)
  choose r hr lr dr using fun i => Radial.radius R.recognition.shapes (V.tubes.emb i)
    h.compact_raw.isClosed (free i)
  let v := fun i => V.u i ∘ Radial.shrink (r i)
  have small (i : ι) : v i '' cap ⊆ V.u i '' cap := by
    unfold v
    rw [image_comp]
    exact image_mono (Radial.emb (hr i) (lr i)).maps.image_subset
  have hv : Tubes cap (sphere 4) v :=
    ⟨fun i => (V.tubes.emb i).comp (Radial.emb (hr i) (lr i)),
      fun i j hij => (V.tubes.disjoint hij).mono (small i) (small j)⟩
  obtain ⟨U,eu⟩ := link_of_tubes R.recognition.link hv
  refine ⟨U,?_,?_,by rw [eu]; exact dr⟩
  · rw [← hV]
    funext i
    rw [LinkData.L,eu]
    exact image_congr fun z hz => congrArg (V.u i) (Radial.belt_fixed (r i) hz)
  · rw [U.interior_eq R.recognition.shapes.capFace,eu]
    intro x hx
    refine ⟨plus_sub hx.1,?_⟩
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact disjoint_left.mp (dr i) hi hx

/-- All geometry and all basings chosen before specifying a word. -/
structure Pattern (c : StandardChart Δ) where
  U : LinkData ι
  A : Four
  u : ι → V → V
  j : Emb A U.X
  b : FreeGroup ι ≃* U.X.π
  r : Emb A A
  s : ℝ
  source : U.L = fun i => slice (c.t i)
  basis : MeridianBasis U.X U.u b
  tubes : DiskTubes (fun i => front (c.t i)) u
  rounding : Rounding (raw u) (corners u) A
  away : ∀ i, Disjoint (U.u i '' cap) (raw u)
  inside : A.pts ⊆ int4 U.X.pts
  init : j.f = id
  iso : Bijective j.π
  inner : MapsTo r.f A.pts (int4 A.pts)
  push : Bijective r.π
  pos : 0 < s
  small : s < 1
  clear : Disjoint (lowerBall s) (r.f '' A.pts)

theorem fixed_pattern (R : Inputs) (c : StandardChart Δ) : Nonempty (Pattern c) := by
  obtain ⟨B,_,hB,_,_⟩ := R.axis.models c.positive (local_front c.small)
  obtain ⟨A,u,k,hu,hz,_,hk,bk,_⟩ := rounded_exterior_of_tubes R.exterior isCompact_empty
    (empty_subset _) c.positive (local_front c.small) hB
  obtain ⟨U,hU,hin,free⟩ := surround R.axis c hu
  obtain ⟨b,hb⟩ := (U.standard R.axis.recognition (by rw [hU]; exact c.unlink)).2
  obtain ⟨B',v,hB',_,hv,bv⟩ := front_group R.axis c.positive hU
  have eq : B.pts = B'.pts := hB.trans ((removed_front _).trans hB'.symm)
  let e := Emb.incl B B' eq.le
  have be : Bijective e.π := e.bijective (by
    change IsDiff id B.pts B'.pts
    rw [eq]
    exact .id _)
  let a := v.comp (e.comp k)
  have ha : a.f = id := by change v.f ∘ id ∘ k.f = _; rw [hv,hk,id_comp,id_comp]
  have ba : Bijective a.π := bv.comp (be.comp bk)
  obtain ⟨l,hl,bl⟩ := U.in_open R.axis.recognition.link R.axis.recognition.shapes.capFace
  have ai := hz.subset.trans hin
  obtain ⟨j,hj,bj⟩ := a.factor_bijective ba l hl bl (by rw [ha]; exact ai.trans inside_subset)
  obtain ⟨I,i,p,hi,ei,bi,bp⟩ := R.axis.recognition.product.collar A
  let r := i.comp p
  have ri : MapsTo r.f A.pts (int4 A.pts) := by
    change MapsTo (i.f ∘ p.f) _ _
    rw [ei,id_comp,← hi]
    exact p.emb.maps
  have asub : A.pts ⊆ plus := hz.subset.trans sdiff_subset
  have rs : r.f '' A.pts ⊆ sphere 4 \ minus := by
    rw [← inside_plus R.axis.disk]
    exact ri.image_subset.trans (Partner.subset_inside asub
      (chart_plus.manifoldDim (manifold_disk (by decide) (by decide))))
  obtain ⟨s,hs,ls,free'⟩ := lower_buffer
    (hz.compact.image_of_continuousOn r.emb.smooth.continuousOn) rs
  exact ⟨⟨U,A,u,j,b,r,s,hU,hb,hu,hz,free,ai,hj.trans ha,bj,ri,bi.comp bp,hs,ls,free'⟩⟩

namespace Pattern

variable (T : Pattern c)

omit [Finite ι]

theorem exterior : DiskExterior Δ T.A := by
  have eq : displayed c.chart Δ = fun i => front (c.t i) := funext c.image
  exact ⟨c.subset,c.chart,T.u,c.diff,by rw [eq]; exact T.tubes,T.rounding⟩

def a : FreeGroup ι ≃* T.A.π := T.b.trans (T.j.equiv T.iso).symm

theorem compatible (w : FreeGroup ι) : T.j.π (T.a w) = T.b w :=
  (T.j.equiv T.iso).apply_symm_apply _

theorem north (R : AxisChoice) : int4 T.A.pts ⊆ sphere 4 \ minus := by
  rw [← inside_plus R.disk]
  exact Partner.subset_inside (T.rounding.subset.trans sdiff_subset)
    (chart_plus.manifoldDim (manifold_disk (by decide) (by decide)))

theorem axis (R : AxisChoice) (w : FreeGroup ι) :
    ∃ t, IsEmb t handle (int4 T.A.pts) ∧ Represents T.A t (T.a w) ∧
      Disjoint (lowerBall T.s) (t '' handle) := by
  have o := orient_of_subset (B := T.A) R (T.rounding.subset.trans
    (sdiff_subset.trans plus_sub))
  obtain ⟨v,hv,rep⟩ := realize_one R.realize o ((T.r.equiv T.push).symm (T.a w))
  have e : T.r.π ((T.r.equiv T.push).symm (T.a w)) = T.a w :=
    (T.r.equiv T.push).apply_symm_apply _
  have m := rep.map T.r
  rw [e] at m
  refine ⟨_,(T.r.emb.restrict Subset.rfl T.inner).comp (Partner.emb_region hv),m,?_⟩
  rw [image_comp]
  exact T.clear.mono_right (image_mono (Partner.emb_region hv).maps.image_subset)

theorem satellite [Finite ι] (R : AxisChoice) (P : Disks.Parametrized) (hj : Hypothesis11 J)
    (fit : MatchesBall J T.s) (w : FreeGroup ι) :
    ∃ (D : LinkData ι) (S : Satellite J w T.U D),
      S.b = T.b ∧ InFront c S ∧ S.Positive ∧ IsEmb S.t handle (int4 T.A.pts) ∧
      Represents T.A S.t (T.a w) := by
  obtain ⟨t,ht,rep,free⟩ := T.axis R w
  have hu : IsEmb t handle (int4 T.U.X.pts) := Partner.emb_target ht (inside_subset.trans T.inside)
  have rw' := rep.map T.j
  rw [T.init,id_comp,T.compatible] at rw'
  have hn := ht.maps.image_subset.trans (T.north R)
  obtain ⟨f,hf,fx⟩ := identify R P T.pos T.small fit
    (Partner.emb_target ht ((T.north R).trans sdiff_subset)) free
  have un : Spanned T.U.L (sphere 4) := by rw [T.source]; exact c.unlink
  obtain ⟨D,S,st,sb,sf⟩ := satellite_from R.recognition.link R.recognition.shapes.capFace
    hj.1 un T.b T.basis hu rw' hf
  obtain ⟨W,ho,hm,hl⟩ := lower_open T.pos
  have pos : InFront c S := by
    refine ⟨T.source,by rw [st]; exact hn,W,ho,hm,?_⟩
    rw [sf]
    exact fx.mono hl
  exact ⟨D,S,sb,pos,⟨_,Motion.refl true (sphere 4) ∅,
    Partner.emb_target chart_minus.toIsEmb pos.lower_out,
    fun _ hx => (pos.lower_fixed (chart_minus.maps hx)).symm⟩,st.symm ▸ ht,st.symm ▸ rep⟩

variable {D : LinkData ι} {w : FreeGroup ι} {S : Satellite J w T.U D} {g : V → V}

/-- Disk tube coordinates on the satellite, transported from the
very same source disk tubes by the smooth satellite identification. -/
def moved (S : Satellite J w T.U D) (i : ι) := S.f ∘ T.u i

theorem moved_tubes (face : bd4 cap = seam) (p : InFront c S)
    (t : IsEmb S.t handle (int4 T.A.pts)) (m : S.Matches g) :
    DiskTubes (upper D) (T.moved S) ∧ g '' raw T.u = raw (T.moved S) ∧
      Disjoint J.ext.pts (⋃ i, T.moved S i '' block) ∧ raw (T.moved S) ⊆ int4 D.X.pts := by
  have clear (i : ι) : Disjoint (S.t '' handle) (T.u i '' block) :=
    (inside_disjoint T.tubes T.rounding.subset i).mono_left t.maps.image_subset
  have sub (i : ι) : MapsTo (T.u i) block (retained S.t) := by
    intro x hx
    exact ⟨(T.tubes.emb i).maps hx,fun b => disjoint_left.mp (clear i)
      (image_mono inside_subset b) ⟨x,hx,rfl⟩⟩
  have eq (i : ι) : EqOn (g ∘ T.u i) (T.moved S i) block := by
    intro x hx
    exact m.outside ⟨plus_sub (sub i hx).1,(sub i hx).2⟩
  have tube : DiskTubes (upper D) (T.moved S) := by
    let h := p.upper_placement
    refine ⟨fun i => h.emb.comp ((T.tubes.emb i).restrict Subset.rfl (sub i)),?_,?_,?_⟩
    · intro i j hij
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact disjoint_left.mp (T.tubes.disjoint hij) ⟨x,hx,rfl⟩
        ⟨y,hy,h.emb.inj (sub j hy) (sub i hx) e⟩
    · exact fun i x hx => (h.face _ (sub i hx)).trans (T.tubes.proper i x hx)
    · intro i
      rw [moved,image_comp,T.tubes.center,p.front_image face]
  have re : g '' raw T.u = raw (T.moved S) := by
    have u : (⋃ i, T.u i '' normalOpen) ⊆ plus := iUnion_subset fun i =>
      (image_mono (show normalOpen ⊆ block from fun _ hx => hx.1)).trans
        (T.tubes.emb i).maps.image_subset
    have e : g '' (⋃ i, T.u i '' normalOpen) = ⋃ i, T.moved S i '' normalOpen := by
      rw [image_iUnion]
      exact iUnion_congr fun i =>
        (image_comp _ _ _).symm.trans (image_congr ((eq i).mono (fun _ hx => hx.1)))
    rw [raw,raw,(p.matches_upper m).inj.image_sdiff_subset u,(p.matches_upper m).image,e]
  refine ⟨tube,re,?_,?_⟩
  · rw [← m.companion]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ b
    obtain ⟨i,y,hy,e⟩ := mem_iUnion.mp b
    exact disjoint_left.mp (clear i) hx
      ⟨y,hy,m.top.inj (plus_sub (sub i hy).1) (S.solid.maps.image_subset hx) ((eq i hy).trans e)⟩
  · rw [← re,D.interior_eq face]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨m.top.maps (plus_sub hx.1),?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [← S.tube_image] at hi
    obtain ⟨y,hy,e⟩ := hi
    have f := S.pattern_sub face i hy
    have yx := m.top.inj f.1 (plus_sub hx.1) ((m.outside f).trans e)
    exact disjoint_left.mp (T.away i) hy (yx.symm ▸ hx)

/-- All the choices in an individual replacement, including the
point-set equality between the sharp exteriors under the matched map. -/
structure Replacement (S : Satellite J w T.U D) (Z : Four) : Prop where
  basis : S.b = T.b
  position : InFront c S
  positive : S.Positive
  tube : IsEmb S.t handle (int4 T.A.pts)
  axis : Represents T.A S.t (T.a w)
  coordinates : DiskTubes (upper D) (T.moved S)
  rounding : Rounding (raw (T.moved S)) (corners (T.moved S)) Z
  replacement : ∃ g, S.Matches g ∧ g '' raw T.u = raw (T.moved S)

/-- Use the transported product tubes, without shrinking or changing
the common spherical unlink data. -/
theorem exterior_data [Finite ι] (R : Inputs) (p : InFront c S)
    (t : IsEmb S.t handle (int4 T.A.pts)) (m : S.Matches g) :
    ∃ (Z : Four) (i : Emb Z D.O) (k : Emb Z D.X),
      DiskTubes (upper D) (T.moved S) ∧ Rounding (raw (T.moved S)) (corners (T.moved S)) Z ∧
      g '' raw T.u = raw (T.moved S) ∧ DiskExterior (c.cut D) Z ∧
      Diffeomorphic (int4 Z.pts) (openDisks (c.cut D)) ∧ J.ext.pts ⊆ int4 Z.pts ∧
      i.f = id ∧ Bijective i.π ∧ k.f = id ∧ Bijective k.π ∧ Z.pts ⊆ int4 D.X.pts := by
  obtain ⟨hu,re,free,fo⟩ := T.moved_tubes R.axis.recognition.shapes.capFace p t m
  obtain ⟨B,v,hB,_,hv,bv,_⟩ := p.positive_group R.axis m
  obtain ⟨Z,hz,hin,a,ha⟩ := R.exterior.rounding hu J.ext.pts J.compact
    (interior_free hu ((p.companion_inside R.axis m).trans sdiff_subset) free)
  obtain ⟨hi,hb'⟩ := R.exterior.collars hu
  rw [← hB] at hb'
  obtain ⟨b,hb⟩ := hb'
  have sub : Z.pts ⊆ B.pts := by
    intro x hx
    have eq : (b (a ⟨x,hx⟩)).val = x := (hb _).trans (ha _)
    exact eq ▸ (b (a ⟨x,hx⟩)).property
  let l := Emb.incl Z B sub
  have bl := Partner.iso_of_equivalence l (a.trans b) (fun x => (hb _).trans (ha x))
  let i := v.comp l
  have ei : i.f = id := by change v.f ∘ id = _; rw [hv,id_comp]
  have bi : Bijective i.π := bv.comp bl
  obtain ⟨j,hj,bj⟩ := D.in_open R.axis.recognition.link R.axis.recognition.shapes.capFace
  have fits := hz.subset.trans fo
  obtain ⟨k,hk,bk⟩ := i.factor_bijective bi j hj bj (by rw [ei]; exact fits.trans inside_subset)
  have up : displayed c.chart (c.cut D) = upper D := funext (c.cut_image D)
  obtain ⟨f,_,hf,_⟩ := hz.round
  refine ⟨Z,i,k,hu,hz,re,⟨c.cut_sub D,c.chart,T.moved S,c.diff,by rw [up]; exact hu,hz⟩,
    ?_,hin,ei,bi,hk.trans ei,bk,fits⟩
  exact (Diffeomorphic.symm ⟨f,hf⟩).trans
    (hi.trans (Diffeomorphic.symm ⟨_,c.cut_complement D⟩))

/-- Compute the meridian basis in the original disk exterior once. -/
theorem original_basis [Finite ι] (R : AxisChoice) :
    ∃ j : Emb T.A T.U.O, j.f = id ∧ Bijective j.π ∧
      ∀ i, Meridian T.U.O (T.U.u i) (j.π (T.a (FreeGroup.of i))) := by
  obtain ⟨v,hv,bv⟩ := T.U.in_open R.recognition.link R.recognition.shapes.capFace
  refine ⟨v.comp T.j,?_,bv.comp T.iso,fun i => ?_⟩
  · change v.f ∘ T.j.f = _
    rw [hv,T.init,id_comp]
  rw [Emb.comp_apply,T.compatible]
  exact ((T.basis i).map v).congr (by rw [hv,id_comp]; exact fun _ _ => rfl)

end Pattern

variable {m : ℕ} {Δ' : Fin m → Region} {c' : StandardChart Δ'} {p : Fin m → ℕ}

theorem Pattern.member (T : Pattern c') (P : SpectrumInputs) (R : Inputs)
    (Q : Disks.Parametrized) (hj : Hypothesis11 J) (fit : MatchesBall J T.s)
    (H : Motion true (sphere 4) ∅) (move : J.tube = H.last ∘ K.tube)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) :
    ∃ (D : LinkData (Fin m)) (Z : Four) (S : Satellite J (axisWord p) T.U D),
      T.Replacement S Z ∧ Realization K c' p J T.U D Z := by
  obtain ⟨D,S,sb,pos,hp',t,rep⟩ := T.satellite R.axis Q hj fit (axisWord p)
  obtain ⟨g,hg⟩ := S.top_map R.axis.axis R.topological hj.2.1
  obtain ⟨Z,i,k,hu,hz,re,ext,hi,ins,ei,bi,ek,bk,fits⟩ := T.exterior_data R pos t hg
  obtain ⟨j,ej,bj,mer⟩ := T.original_basis R.axis
  have face := R.axis.recognition.shapes.capFace
  have hw := BrunnianWord.axis hm hp
  have no := excluded R.axis.axis R.essential S hj hw.1 i ei bi ins
  have diff := (nonstandard R.axis c' no hi).1
  have disk : DiskConclusion Δ' (c'.cut D) Z :=
    ⟨pos.link R.axis.disk face,pos.boundary R.axis.disk face,pos.topological R.axis.disk face hg,
      fun e => diff (open_of_pair e (c'.cut_sub D)),pos.proper R.axis R.move R.extension hw,
      ext,hz.compact,hi⟩
  exact ⟨D,Z,S,⟨sb,pos,hp',t,rep,hu,hz,g,hg,re⟩,hj,⟨H,move⟩,
    ⟨S,pos,hp',T.A,j,T.a,T.exterior,T.rounding.compact,ej,bj,t,rep,mer⟩,
    disk,fun d => pos.capped d face,ins,⟨k,ek,bk,fits⟩,
    disk_spectra P hj hm hp S i ei bi ins⟩

end Brunnian.Relative.Uniform

namespace Brunnian
open Set Function KnotUnits Relative Relative.Uniform

/-- Corollary 4.5 with one fixed companion, one ambient motion of the
original companion, one fixed double chart, and the same marked unlink
and compact standard disk exterior for every member of the family. -/
theorem corollary_4_5_uniform {M : Four} {K : Tubed M} {m : ℕ} {Δ : Fin m → Region}
    (P : SpectrumInputs) (R : Relative.Inputs) (Q : Disks.Parametrized)
    (h : Hypothesis11 K) (hm : 2 ≤ m) (c : StandardChart Δ) :
    ∃ (T : Pattern c) (J : Tubed M) (H : Motion true (sphere 4) ∅)
      (D : ℕ → LinkData (Fin m)) (Z : ℕ → Four)
      (S : ∀ n, Satellite J (axisWord (axisFamily m n)) T.U (D n)),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧
      (∀ n, T.Replacement (S n) (Z n) ∧ Realization K c (axisFamily m n) J T.U (D n) (Z n)) ∧
      SphereFamily D (fun _ => T.U) ∧ DiskFamily Δ (fun n => c.cut (D n)) Z := by
  obtain ⟨T⟩ := fixed_pattern R c
  obtain ⟨J,H,move,hj,fit⟩ := set_companion (Disks.standard_signs Q) h T.pos T.small
  choose D Z S x using fun n => T.member P R Q hj fit H move hm (axisFamily_pos _ n)
  have f (n : ℕ) := (x n).2
  have sf := sphere_family P hm (K := fun _ => J) (fun _ => hj) S
  refine ⟨T,J,H,D,Z,S,move,hj,x,sf,fun n => (f n).disk,?_,c.double R.axis.disk,D,
    (fun _ => T.U),fun n => (f n).cap R.axis.disk,sf,fun n => (f n).spectra⟩
  intro i j hij
  refine (f i).spectra.distinct (f j).spectra P.links.recognition.product
    (axisFamily_pos _ _) (axisFamily_pos _ _) ?_ (f i).disk (f j).disk
  rintro ⟨σ,e⟩
  exact hij (axisFamily_eq_of_perm hm σ e)

end Brunnian
