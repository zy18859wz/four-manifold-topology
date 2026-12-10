import EndpointChartCover
import EmbeddedSurfaces.Geometry.RimImmersion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth chart-ball insertion of the actual framed sphere surfaces. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion
section Immersion
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℝ, B) ∞ Y]
  {S X : Type} [TopologicalSpace S] [ChartedSpace A S] [TopologicalSpace X] [ChartedSpace B X]


/-- Local ambient changes of coordinates transport the parametrized immersion,
including its constant transverse model. -/
private theorem immersion {f : S → X} {x : S} (hcont : Continuous f)
    (h : IsImmersionAtOfComplement C 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x)
    (d : PartialDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, B) X Y ∞) (hx : f x ∈ d.source) :
    IsImmersionAtOfComplement C 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (d ∘ f) x := by
  let U := f ⁻¹' d.source
  have hU : IsOpen U := d.open_source.preimage hcont
  let a := h.domChart.restr U
  let b := d.symm.toOpenPartialHomeomorph.trans h.codChart
  have ha : a.source = h.domChart.source ∩ U := by
    simp [a,hU.interior_eq]
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, B) ∞ Y := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (d.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right
    · exact d.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono inter_subset_left)
        inter_subset_right
  apply IsImmersionAtOfComplement.mk_of_charts h.equiv a b
  · rw [ha]; exact ⟨h.mem_domChart_source, hx⟩
  · exact ⟨d.map_source hx, by
      change d.toPartialEquiv.symm (d (f x)) ∈ h.codChart.source
      rw [d.left_inv hx]; exact h.mem_codChart_source⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, A)) h.domChart_mem_maximalAtlas hU
  · exact hb
  · intro y hy
    rw [ha] at hy
    exact ⟨d.map_source hy.2, by
      change d.toPartialEquiv.symm (d (f y)) ∈ h.codChart.source
      rw [d.left_inv hy.2]; exact h.source_subset_preimage_source hy.1⟩
  · intro y hy
    have hyv := (a.extend 𝓘(ℝ, A)).map_target hy
    rw [OpenPartialHomeomorph.extend_source, ha] at hyv
    change h.domChart.symm y ∈ h.domChart.source ∩ U at hyv
    have hy' : y ∈ (h.domChart.extend 𝓘(ℝ, A)).target := by
      rw [OpenPartialHomeomorph.extend_target] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩
    change h.codChart (d.toPartialEquiv.symm (d (f (h.domChart.symm y)))) = _
    rw [d.left_inv hyv.2]
    exact h.writtenInCharts hy'

end Immersion

variable {S : ClosedOriented 2} {o : Orientation 4 (StandardSphere 4)}
abbrev Sphere (o : Orientation 4 (StandardSphere 4)) := roundSphere 4 (by decide) o
variable (B : Embedded S (Sphere o)) (q : S.carrier) (X : ClosedOriented 4) (x : X.carrier)

/-- The point actually used to puncture the ambient sphere lies on the old
tube at normal coordinate one. -/
def pole : StandardSphere 4 := (B.section q).val

theorem misses (s : S.carrier) : B.map s ≠ pole B q :=
  fun h=>(B.section q).property ⟨s,h⟩

private instance : Fact (Module.finrank ℝ (Euclid (4+1))=4+1) := ⟨finrank_euclideanSpace_fin⟩

private def puncturedChart (p : StandardSphere 4) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (StandardSphere 4) (Euclid 4) ∞ := by
  let a := stereographic' 4 p
  have ha : a∈IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
    IsManifold.subset_maximalAtlas (show a∈atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
  exact { toPartialEquiv := a.toPartialEquiv
          open_source := a.open_source, open_target := a.open_target
          contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha
          contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha }

private def ambientChart : PartialDiffeomorph (𝓡 4) (𝓡 4) X.carrier (Euclid 4) ∞ := by
  let c := chartAt (Euclid 4) x
  have hc := IsManifold.subset_maximalAtlas (I:=𝓡 4) (n:=∞) (chart_mem_atlas _ x)
  exact { toPartialEquiv := c.toPartialEquiv, open_source := c.open_source, open_target := c.open_target
          contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
          contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }

private def compression (a : Euclid 4) (r : ℝ) (hr : 0<r) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (Euclid 4) (Euclid 4) ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall a r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall a r).open_source
  open_target := (OpenPartialHomeomorph.univBall a r).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    change ContMDiffOn _ _ _ (OpenPartialHomeomorph.univBall a r).symm _
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

private theorem available : ∃ r>0, Metric.ball ((ambientChart X x) x) r ⊆ (ambientChart X x).target :=
  Metric.isOpen_iff.mp (ambientChart X x).open_target ((ambientChart X x) x)
    ((ambientChart X x).map_source (mem_chart_source _ x))

def radius := (available X x).choose
theorem radius_pos : 0<radius X x := (available X x).choose_spec.1

/-- The open subset of the target manifold is the inverse image in the chart
of an honest Euclidean ball, centered at the chosen point. -/
def ball : Set X.carrier := { y | y∈(ambientChart X x).source ∧
  (ambientChart X x) y∈Metric.ball ((ambientChart X x) x) (radius X x) }

def changeAmbient : PartialDiffeomorph (𝓡 4) (𝓡 4) (StandardSphere 4) X.carrier ∞ :=
  ((puncturedChart (pole B q)).trans (compression ((ambientChart X x) x) (radius X x) (radius_pos X x))).trans
    (ambientChart X x).symm

private theorem compressed (v : Euclid 4) :
    compression ((ambientChart X x) x) (radius X x) (radius_pos X x) v ∈
      Metric.ball ((ambientChart X x) x) (radius X x) := by
  let β := OpenPartialHomeomorph.univBall ((ambientChart X x) x) (radius X x)
  have s : v∈β.source := by rw [show β.source=univ from OpenPartialHomeomorph.univBall_source _ _]; trivial
  change β v∈Metric.ball ((ambientChart X x) x) (radius X x)
  simpa only [β,OpenPartialHomeomorph.univBall_target _ (radius_pos X x)] using β.map_source s

theorem in_source (p : StandardSphere 4) : p∈(changeAmbient B q X x).source ↔ p≠pole B q := by
  let s := puncturedChart (pole B q)
  have ps : s.source={pole B q}ᶜ := stereographic'_source (n:=4) (pole B q)
  let c := ambientChart X x
  let b := compression (c x) (radius X x) (radius_pos X x)
  have bs : b.source=univ := OpenPartialHomeomorph.univBall_source _ _
  change (p∈s.source ∧ s p∈b.source) ∧ b (s p)∈c.target ↔ _
  rw [ps,bs]
  exact ⟨fun h=>h.1.1,fun h=>⟨⟨h,mem_univ _⟩,(available X x).choose_spec.2 (compressed X x _)⟩⟩

theorem in_target (y : X.carrier) : y∈(changeAmbient B q X x).target ↔ y∈ball X x := by
  let s := puncturedChart (pole B q)
  let c := ambientChart X x
  let b := compression (c x) (radius X x) (radius_pos X x)
  have st : s.target=univ := stereographic'_target (n:=4) (pole B q)
  have bt : b.target=Metric.ball (c x) (radius X x) := OpenPartialHomeomorph.univBall_target _ (radius_pos X x)
  change (y∈c.source ∧ c y∈b.target ∧ b.symm (c y)∈s.target) ↔ _
  rw [st,bt]
  exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,mem_univ _⟩⟩

/-- A literal smooth copy of the same parametrized surface in the chosen ball. -/
def insert : SurfaceIn X where
  surface := S
  parametrization := changeAmbient B q X x ∘ B.map
  embedded := by
    let d := changeAmbient B q X x
    have inside (s : S.carrier) : B.map s∈d.source := (in_source B q X x _).2 (misses B q s)
    have hc := B.smoothEmbedding.isEmbedding.continuous
    refine ⟨?_,((d.toOpenPartialHomeomorph.continuousOn.comp_continuous hc inside).isClosedEmbedding
      (fun h k eqn=>B.smoothEmbedding.isEmbedding.injective (d.injOn (inside h) (inside k) eqn))).isEmbedding⟩
    obtain ⟨C,gr,space,hs⟩ := B.smoothEmbedding.isImmersion
    exact ⟨C,gr,space,fun a=>immersion hc (hs a) d (inside a)⟩

theorem in_ball (s : S.carrier) : (insert B q X x).parametrization s∈ball X x :=
  (in_target B q X x _).1 ((changeAmbient B q X x).map_source ((in_source B q X x _).2 (misses B q s)))

theorem in_chart (s : S.carrier) : (insert B q X x).parametrization s∈(chartAt (Euclid 4) x).source :=
  (in_ball B q X x s).1

/-- On the ball, the pair comparison gives an actual homeomorphism between
the two complements. The left hand exterior still has the distinct pole removed. -/
def exterior :
    {y : OpenComplement B.map // y.val≠pole B q} ≃ₜ
      {y : OpenComplement (insert B q X x).parametrization // y.val∈ball X x} := by
  let d := changeAmbient B q X x
  have inside (s : S.carrier) : B.map s∈d.source := (in_source B q X x _).2 (misses B q s)
  let Z := {y : OpenComplement B.map // y.val≠pole B q}
  let W := {y : OpenComplement (insert B q X x).parametrization // y.val∈ball X x}
  have src (z : Z) : z.val.val∈d.source := (in_source B q X x _).2 z.property
  have dst (w : W) : w.val.val∈d.target := (in_target B q X x _).2 w.property
  have forward (z : Z) : d z.val.val∉range (insert B q X x).parametrization := by
    rintro ⟨s,he⟩
    exact z.val.property ⟨s,d.injOn (inside s) (src z) he⟩
  have backward (w : W) : d.symm w.val.val∉range B.map := by
    rintro ⟨s,he⟩
    exact w.val.property ⟨s,(congrArg d he).trans (d.right_inv (dst w))⟩
  let f (z : Z) : W := ⟨⟨_,forward z⟩,(in_target B q X x _).1 (d.map_source (src z))⟩
  let g (w : W) : Z := ⟨⟨_,backward w⟩,(in_source B q X x _).1 (d.map_target (dst w))⟩
  refine ⟨⟨f,g,fun z=>Subtype.ext (Subtype.ext (d.left_inv (src z))),fun w=>Subtype.ext (Subtype.ext (d.right_inv (dst w)))⟩,?_,?_⟩
  · exact ((d.toOpenPartialHomeomorph.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) src).subtype_mk forward).subtype_mk _
  · exact ((d.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) dst).subtype_mk backward).subtype_mk _

private abbrev SM := (𝓡 2).prod 𝓘(ℝ,ℂ)

private def shrink (S : ClosedOriented 2) :
    PartialDiffeomorph SM SM (S.carrier × ℂ) (S.carrier × ℂ) ∞ := by
  let d := (OpenPartialHomeomorph.refl S.carrier).prod (OpenPartialHomeomorph.univBall (0:ℂ) 1)
  refine {toPartialEquiv := d.toPartialEquiv, open_source := d.open_source, open_target := d.open_target
          contMDiffOn_toFun := (contMDiff_fst.prodMk
            (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)).contMDiffOn
          contMDiffOn_invFun := ?_}
  intro z hz
  have im : z.2∈Metric.ball (0:ℂ) 1 := by
    have t := hz.2
    rwa [OpenPartialHomeomorph.univBall_target (0:ℂ) one_pos] at t
  have rev : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0:ℂ) 1).symm z.2 :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds im)
  exact (contMDiffAt_fst.prodMk (rev.contMDiffAt.comp z contMDiffAt_snd)).contMDiffWithinAt

private def oldTube : PartialDiffeomorph SM (𝓡 4) (S.carrier × ℂ) (StandardSphere 4) ∞ :=
  { toPartialEquiv := B.tube.chart.toPartialEquiv
    open_source := B.tube.chart.open_source, open_target := B.tube.chart.open_target
    contMDiffOn_toFun := B.forward.contMDiffOn, contMDiffOn_invFun := B.backward }

private def insertedTube := ((shrink S).trans (oldTube B)).trans (changeAmbient B q X x)

private theorem full : (insertedTube B q X x).source=univ := by
  apply eq_univ_of_forall
  rintro ⟨s,z⟩
  let b := OpenPartialHomeomorph.univBall (0:ℂ) 1
  have src : z∈b.source := by rw [show b.source=univ from OpenPartialHomeomorph.univBall_source _ _]; trivial
  have lt : ‖b z‖<1 := by
    have t := b.map_source src
    simpa only [b,OpenPartialHomeomorph.univBall_target (0:ℂ) one_pos,Metric.mem_ball,dist_zero_right] using t
  refine ⟨⟨⟨mem_univ _,src⟩,B.tube.full ▸ mem_univ _⟩,(in_source B q X x _).2 ?_⟩
  intro eqn
  change B.tube.chart (s,b z) = B.tube.chart (q,1) at eqn
  have e := congrArg Prod.snd ((B.tube.chart.isOpenEmbedding B.tube.full).injective eqn)
  change b z = 1 at e
  simp [e] at lt

/-- The actual framed surface also fits in the ball. Radial compression
of the original normal coordinate to norm strictly less than one avoids
the deleted point on the original unit normal fiber. -/
def framed : Embedded S X := by
  let d := insertedTube B q X x
  refine { map := (insert B q X x).parametrization, smoothEmbedding := (insert B q X x).embedded
           tube := {chart := d.toOpenPartialHomeomorph,full := full B q X x,zero := ?_}
           forward := contMDiffOn_univ.mp ((full B q X x) ▸ d.contMDiffOn_toFun)
           backward := d.contMDiffOn_invFun }
  intro s
  change changeAmbient B q X x (B.tube.chart (s,OpenPartialHomeomorph.univBall (0:ℂ) 1 0)) = changeAmbient B q X x (B.map s)
  rw [OpenPartialHomeomorph.univBall_apply_zero,B.tube.zero]

theorem framed_tube (s : S.carrier) (z : ℂ) :
    (framed B q X x).tube.chart (s,z) =
      changeAmbient B q X x (B.tube.chart (s,OpenPartialHomeomorph.univBall (0:ℂ) 1 z)) := rfl

theorem framed_in_ball (s : S.carrier) (z : ℂ) : (framed B q X x).tube.chart (s,z)∈ball X x := by
  apply (in_target B q X x _).1
  exact (changeAmbient B q X x).map_source (show (s,z)∈(insertedTube B q X x).source from full B q X x ▸ mem_univ _).2

end EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion.insert
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion.in_ball
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion.exterior
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion.framed
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallInsertion.framed_in_ball
