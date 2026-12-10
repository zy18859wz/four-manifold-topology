import EmbeddedSurfaces.Geometry.SeedSmoothLevelTube

/-! Simultaneous smooth coordinates about the whole compact regular curve.
The two scalar functions themselves are the two actual normal coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
private abbrev RI := 𝓘(ℝ,ℝ)
private abbrev CM := RI.prod 𝓘(ℝ,ℂ)
private abbrev J := Complex.equivRealProdCLM
variable {g : ℕ} (D : Data g)

private def compress (r : ℝ) (hr : 0<r) :
    PartialDiffeomorph CM CM (D.Curve × ℂ) (D.Curve × ℂ) ∞ := by
  let e := (OpenPartialHomeomorph.refl D.Curve).prod (OpenPartialHomeomorph.univBall (0:ℂ) r)
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)).contMDiffOn
    contMDiffOn_invFun := by
      intro q hq
      have ht : q.2 ∈ Metric.ball 0 r := OpenPartialHomeomorph.univBall_target (0:ℂ) hr ▸ hq.2
      have h : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0:ℂ) r).symm q.2 := OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
      exact (contMDiffAt_fst.prodMk (h.contMDiffAt.comp q contMDiffAt_snd)).contMDiffWithinAt }

private theorem uncompressed {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
    [Nonempty D.Curve] (f : D.Curve→X) (φ : D.Curve × ℂ→X) (inj : Injective f) (zero : ∀s, φ (s,0)=f s)
    (loc : ∀ s, IsLocalDiffeomorphAt CM I ∞ φ (s,0)) :
    ∃ B : PartialDiffeomorph CM I (D.Curve × ℂ) X ∞, (∀s, (s,0)∈ B.source) ∧ EqOn φ B B.source := by
  obtain ⟨r,K,hr,eqn,fwd,inv⟩ := ProductTube.smooth_of_germ_radial RI I f φ inj zero loc
  let C := compress D r hr
  let T : PartialDiffeomorph CM I (D.Curve × ℂ) X ∞ := {
    toPartialEquiv := K.chart.toPartialEquiv
    open_source := K.chart.open_source
    open_target := K.chart.open_target
    contMDiffOn_toFun := fwd.contMDiffOn
    contMDiffOn_invFun := inv }
  let B := C.symm.trans T
  have source (z : D.Curve × ℂ) : z ∈ T.source := K.full ▸ mem_univ _
  have equal (z : D.Curve × ℂ) : T z=φ (C z) := eqn .. 
  refine ⟨B,fun s => ⟨⟨mem_univ _,?_⟩,source _⟩,?_⟩
  · change (0:ℂ)∈(OpenPartialHomeomorph.univBall 0 r).target
    rw [OpenPartialHomeomorph.univBall_target 0 hr]
    exact Metric.mem_ball_self hr
  · intro z hz
    change φ z=T (C.symm z)
    exact (congrArg φ (C.right_inv hz.1)).symm.trans (equal _).symm

/-- A single ambient partial diffeomorphism straightens both defining functions
along every component. The first normal coordinate is the polynomial level,
and the second normal coordinate is the smooth separator. -/
theorem straightened [Nonempty D.Curve] :
    ∃ e : PartialDiffeomorph CM 𝓘(ℝ,Space) (D.Curve × ℂ) Space ∞,
      (∀ p : D.Curve, (p,0)∈e.source ∧ e (p,0)=p.val) ∧ ∀ q∈e.source, D.pair (e q)=J q.2 := by
  have zf (p : D.Curve) : normalMap D (p,0)=p.val := by change p.val + frame D p.val (J 0)=_; rw [map_zero,map_zero,add_zero]
  have zh (p : D.Curve) : heights D (p,0)=(p,0) := by
    change (p,J.symm (D.pair (normalMap D (p,0))))=(p,0)
    rw [zf,show D.pair p.val=0 from p.property,map_zero]
  obtain ⟨F,f0,fEq⟩ := uncompressed D 𝓘(ℝ,Space) Subtype.val (normalMap D) Subtype.val_injective zf (fun s => (local_coordinates D s).1)
  obtain ⟨H,h0,hEq⟩ := uncompressed D CM (fun p => (p,(0:ℂ))) (heights D) (fun _ _ eq => congrArg Prod.fst eq) zh (fun s => (local_coordinates D s).2)
  have hfix (p : D.Curve) : H (p,0)=(p,0) := (hEq (h0 p)).symm.trans (zh p)
  have invfix (p : D.Curve) : H.symm (p,0)=(p,0) := (congrArg H.symm (hfix p)).symm.trans (H.left_inv (h0 p))
  have m (p : D.Curve) : H.symm (p,0)∈F.source := by rw [invfix]; exact f0 p
  refine ⟨H.symm.trans F,fun p => ⟨⟨hfix p ▸ H.map_source (h0 p),m p⟩,?_⟩,?_⟩
  · change F (H.symm (p,0))=p.val
    rw [invfix,←fEq (f0 p),zf]
  · intro q hq
    have eqn : heights D (H.symm q)=q := (hEq (H.map_target hq.1)).trans (H.right_inv hq.1)
    have sec := congrArg (fun w : D.Curve × ℂ => J w.2) eqn
    change D.pair (F (H.symm q))=_
    exact (congrArg D.pair (fEq (show H.symm q∈F.source from hq.2))).symm.trans ((J.apply_symm_apply _).symm.trans sec)

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.straightened
