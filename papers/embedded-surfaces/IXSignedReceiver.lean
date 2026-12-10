import IXSignedMeridians
import TauCeti.AlgebraicTopology.Singular.Sphere

/-! Reverse the parametrization of a receiving knot by an actual smooth
reflection of its unit source circle. The unit normal is conjugated to retain
the positive orientation of the ambient tubular chart. -/
noncomputable section
open Set Function Topology CategoryTheory Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver
open KnotChartSign LocalOrientation ChartLocalization SeifertGeometry
local instance dim (n : ℕ) : Fact (Module.finrank ℝ (Euclid (n+1))=n+1) := ⟨finrank_euclideanSpace_fin⟩

private def axis : Euclid 2 := EuclideanSpace.single (0:Fin 2) 1
private theorem nz : axis ≠ 0 := by intro e; have := congrArg (fun v:Euclid 2=>v 0) e; simp [axis] at this
private def reflOp := (ℝ ∙ axis)ᗮ.reflection
private abbrev Rmap := reflOp.toLinearIsometry.unitSphereMap
private theorem invol (x : StandardSphere 1) : Rmap (Rmap x)=x :=
  Subtype.ext ((ℝ ∙ axis)ᗮ.reflection_reflection x.val)
private theorem differentiable : ContMDiff (𝓡 1) (𝓡 1) ∞ Rmap :=
  (reflOp.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_sphere (n:=1))).codRestrict_sphere (fun x=>(Rmap x).property)

def flip : StandardSphere 1 ≃ₘ⟮𝓡 1,𝓡 1⟯ StandardSphere 1 where
  toFun := Rmap
  invFun := Rmap
  left_inv := invol
  right_inv := invol
  contMDiff_toFun := differentiable
  contMDiff_invFun := differentiable

theorem degree : (integralHomology 1).map (TopCat.ofHom (flip.toHomeomorph : C(StandardSphere 1,StandardSphere 1))) = -𝟙 _ := by
  let s := TauCeti.reducedSingularHomologySuccIso R 0
  let f := TopCat.ofHom (flip.toHomeomorph : C(StandardSphere 1,StandardSphere 1))
  have n := s.hom.naturality f
  have r := TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap R (n:=1) (finrank_euclideanSpace_fin (𝕜:=ℝ)) nz
  change (TauCeti.reducedSingularHomologyFunctor R 1).map f = -𝟙 _ at r
  rw [r,Preadditive.neg_comp,Category.id_comp] at n
  apply (cancel_epi (s.hom.app (TopCat.of (StandardSphere 1)))).1
  rw [Preadditive.comp_neg,Category.comp_id]
  exact n.symm

private theorem comp_embedding (K : ClassicalKnot) : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K.val ∘ flip) := by
  let h := K.property.isImmersion
  refine ⟨IsImmersionOfComplement.isImmersion (F:=h.complement) (fun x=>?_),K.property.isEmbedding.comp flip.toHomeomorph.isEmbedding⟩
  let j:=h.isImmersionOfComplement_complement (flip x)
  let D:=flip.toHomeomorph.transOpenPartialHomeomorph j.domChart
  apply IsImmersionAtOfComplement.mk_of_continuousAt ((K.property.isEmbedding.continuous.comp flip.continuous).continuousAt) j.equiv D j.codChart
    (by simpa [D] using j.mem_domChart_source) j.mem_codChart_source _ j.codChart_mem_maximalAtlas
  · intro t ht
    have mem : t ∈ (j.domChart.extend (𝓡 1)).target := by simpa [D] using ht
    simpa [D,Function.comp_def] using j.writtenInCharts mem
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas j.domChart_mem_maximalAtlas).comp (flip.contMDiff.contMDiffOn) (by intro y hy; exact hy)
    · have m:=flip.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas j.domChart_mem_maximalAtlas)
      simpa [D] using m

def reversed (K : ClassicalKnot) : ClassicalKnot := ⟨K.val ∘ flip,comp_embedding K⟩

private theorem ordered_comp {k : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (u : C(Fin (k+1)→ℝ,Y)) (hu : Injective u) (f : C(Y,Z)) (hf : Injective f) :
    TopPair.singularHomologyMap (punctureMap f hf (u 0)) R (k+1) (orderedClass u hu) =
      orderedClass (f.comp u) (hf.comp hu) := by
  rw [←ordered_naturality u hu,←ordered_naturality (f.comp u) (hf.comp hu),←ModuleCat.comp_apply,
    ←TopPair.singularHomologyMap_comp]
  rfl

private def line (u : C(Line,StandardSphere 1)) : C(Line,StandardSphere 1) :=
  (flip.toHomeomorph : C(StandardSphere 1,StandardSphere 1)).comp (u.comp (reverseLine : C(Line,Line)))

private theorem line_positive (u : C(Line,StandardSphere 1)) (pos : PositiveChart (SeifertGeometry.round 0) u) :
    PositiveChart (SeifertGeometry.round 0) (line u) := by
  let F:=(flip.toHomeomorph : C(StandardSphere 1,StandardSphere 1))
  let v:=u.comp (reverseLine : C(Line,Line))
  let P:=punctureMap F flip.injective (v 0)
  have op:=pos.1.comp reverseLine.isOpenEmbedding
  apply (positive_iff_local (SeifertGeometry.round 0) (F.comp v) (flip.toHomeomorph.isOpenEmbedding.comp op)).2
  rw [←ordered_comp v op.injective F flip.injective]
  have n:=TopPair.singularHomologyπ_naturality P R 1
  have neg : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst P)) R 1 = -𝟙 _ := degree
  rw [neg,Preadditive.neg_comp,Category.id_comp] at n
  have e:=congrArg (fun f=>f ((SeifertGeometry.round 0) 1)) n
  change -_ = TopPair.singularHomologyMap P R 1 ((puncture (u 0)).singularHomologyπ R 1 ((SeifertGeometry.round 0) 1)) at e
  change TopPair.singularHomologyMap P R 1 (orderedClass v op.injective)=_
  rw [Tangent.reverses u pos.1,(positive_iff_local (SeifertGeometry.round 0) u pos.1).mp pos,map_neg,←e,neg_neg]
  rfl

private def quarter : Space ≃ₜ Space where
  toFun v := ![-v 2,v 1,v 0]
  invFun v := ![v 2,v 1,-v 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi (fun i=>by fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := continuous_pi (fun i=>by fin_cases i <;> simp <;> fun_prop)

private theorem unit_square {H : Type} [AddCommGroup H] [Module ℤ H] (B : ℤ ≃ₗ[ℤ] H) (f : H ≃ₗ[ℤ] H)
    (x : H) : f (f x)=x := by
  let g:=(B.trans f).trans B.symm
  have rate (z : ℤ) : g z=z*g 1 := by
    calc g z = g (z • (1:ℤ)) := congrArg g (by simp)
         _ = _ := g.map_smul z 1
  have one := rate (g.symm 1)
  rw [g.apply_symm_apply] at one
  have cases := Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using one.symm : g 1*g.symm 1=1)
  obtain ⟨y,rfl⟩:=B.surjective x
  have twice : g (g y)=y := by
    rw [rate (g y),rate y]
    rcases cases with h|h <;> simp [h]
  apply B.symm.injective
  simpa [g] using twice

private def punctureTo {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,Z)) (hf : Injective f) (p : Y) (q : Z) (val : f p=q) :
    puncture p ⟶ puncture q :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (fun _ hx eq=>hx (hf (eq.trans val.symm)))

private theorem positive_at {k : ℕ} {Y : Type} [TopologicalSpace Y] (o : Orientation (k+1) Y)
    (u : C(Fin (k+1)→ℝ,Y)) (hu : IsOpenEmbedding u) (y : Y) (eqn : u 0=y) :
    PositiveChart o u ↔ TopPair.singularHomologyMap (punctureTo u hu.injective 0 y eqn) R (k+1)
      (orderedClass (realChart k) injective_id)=(puncture y).singularHomologyπ R (k+1) (o 1) := by
  subst y
  exact (positive_iff_local o u hu).trans ((ordered_naturality u hu.injective) ▸ Iff.rfl)

private theorem punctureTo_iso (q : C(Space,Space)) (hq : IsOpenEmbedding q) (a : Space) (eqn : q 0=a) :
    IsIso (TopPair.singularHomologyMap (punctureTo q hq.injective 0 a eqn) R 3) := by
  subst a
  exact punctureMap_iso q hq 0 3

private theorem half_positive (v : C(Space,StandardSphere 3)) (pos : PositiveChart (SeifertGeometry.round 2) v) :
    PositiveChart (SeifertGeometry.round 2) ((v.comp (quarter : C(Space,Space))).comp (quarter : C(Space,Space))) := by
  let q:=(quarter : C(Space,Space))
  have zero : q (0:Space)=0 := by ext i; fin_cases i <;> simp [q,quarter]
  let P:=punctureTo q quarter.injective 0 0 zero
  let L:=TopPair.singularHomologyMap P R 3
  have iso : IsIso L := punctureTo_iso q quarter.isOpenEmbedding 0 zero
  let b:=LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (orderedClass (realChart 2) injective_id)) (euclideanBasis 2)
  let z:=orderedClass (realChart 2) injective_id
  have twice : L (L z)=z := unit_square b (asIso L).toLinearEquiv z
  let u:=(v.comp q).comp q
  have hu : IsOpenEmbedding u := (pos.1.comp quarter.isOpenEmbedding).comp quarter.isOpenEmbedding
  have zero' : u 0=v 0 := by change v (q (q 0))=_; rw [zero,zero]
  apply (positive_at _ u hu (v 0) zero').mpr
  let j:=punctureMap v pos.1.injective 0
  have eqn : P ≫ P ≫ j = punctureTo u hu.injective 0 (v 0) zero' := by ext : 2 <;> rfl
  rw [←eqn,TopPair.singularHomologyMap_comp,TopPair.singularHomologyMap_comp,
    ModuleCat.comp_apply,ModuleCat.comp_apply]
  change TopPair.singularHomologyMap j R 3 (L (L z))=_
  rw [twice]
  exact (ordered_naturality v pos.1.injective).trans ((positive_iff_local _ _ pos.1).mp pos)

private def product {K : ClassicalKnot} (D : ProductTube K.val) : ProductTube (reversed K).val where
  chart := (flip.toHomeomorph.prodCongr Complex.conjCLE.toHomeomorph).toOpenPartialHomeomorph.trans D.chart
  full := by simp [D.full]
  zero x := by change D.chart (flip x,conj (0:ℂ))=_; rw [map_zero,D.zero]; rfl

private theorem product_chart {K : ClassicalKnot} (T : Compact.Tube K) :
    Compact.chart (product T.product) (line T.along)=
    (((Compact.chart T.product T.along).comp (quarter : C(Space,Space))).comp (quarter : C(Space,Space))) := by
  ext v : 1
  change T.product.chart (flip (flip (T.along (-((Compact.split v).1)))),conj (Rim.History.ProductChartTurn.normal (Compact.split v).2)) = _
  rw [show flip (flip (T.along (-((Compact.split v).1))))=T.along (-((Compact.split v).1)) from invol _]
  congr 1
  apply Prod.ext
  · apply congrArg T.along
    ext i; fin_cases i; rfl
  · apply Complex.ext <;> rfl

def tube {K : ClassicalKnot} (T : Compact.Tube K) : Compact.Tube (reversed K) where
  product := product T.product
  along := line T.along
  tangentPositive := line_positive _ T.tangentPositive
  ambientPositive := (product_chart T) ▸ half_positive _ T.ambientPositive

theorem exterior_eq {K : ClassicalKnot} (T : Compact.Tube K) : (tube T).product.exterior=T.product.exterior := by
  apply congrArg compl
  ext y
  constructor
  · rintro ⟨⟨x,z⟩,h,rfl⟩
    exact ⟨(flip x,conj z),by simpa using h,rfl⟩
  · rintro ⟨⟨x,z⟩,h,rfl⟩
    refine ⟨(flip x,conj z),by simpa using h,?_⟩
    change T.product.chart (flip (flip x),conj (conj z))=_
    rw [show flip (flip x)=x from invol x,starRingEnd_self_apply]

private theorem fiber_val {K : ClassicalKnot} (T : Compact.Tube K) (z : Circle) :
    (Compact.fiber (tube T) z).val=(Compact.fiber T z⁻¹).val := by
  change T.product.chart (flip (flip (T.along (-0))),conj z.val)=T.product.chart (T.along 0,(z⁻¹:Circle).val)
  rw [show flip (flip (T.along (-0)))=T.along (-0) from invol _,neg_zero,Circle.coe_inv_eq_conj]

private def exteriorHomeo {K : ClassicalKnot} (T : Compact.Tube K) := Homeomorph.setCongr (exterior_eq T)
private theorem fiber_one {K : ClassicalKnot} (T : Compact.Tube K) :
    exteriorHomeo T (Compact.fiber (tube T) 1)=Compact.fiber T 1 :=
  Subtype.ext ((fiber_val T 1).trans (by rw [inv_one]))

private def compareAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X≃ₜY) (x : X)
    (y : Y) (h : e x=y) : Loops X x ≃* Loops Y y := by
  subst y; exact RimIncidence.loopEquiv e.toHomotopyEquiv x

private theorem compareAt_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X≃ₜY) (x : X) (y : Y) (h : e x=y) (a : Path x x) (b : Path y y)
    (agree : ∀ t,e (a t)=b.symm t) : compareAt e x y h (toLoop (.mk a))=(toLoop (.mk b))⁻¹ := by
  subst y
  have paths : a.map e.continuous=b.symm := by ext t; exact agree t
  change toLoop (.mk (a.map e.continuous))=_
  rw [paths]; rfl

def group {K : ClassicalKnot} (T : Compact.Tube K) : Compact.group (tube T) ≃* Compact.group T :=
  compareAt (exteriorHomeo T) _ _ (fiber_one T)

theorem word {K : ClassicalKnot} (T : Compact.Tube K) : group T (Compact.word (tube T))=(Compact.word T)⁻¹ := by
  apply compareAt_inverse (exteriorHomeo T) _ _ (fiber_one T) (Compact.clock (tube T)) (Compact.clock T)
  intro t
  apply Subtype.ext
  apply (fiber_val T (Rim.Cutoff.turn t)).trans
  apply congrArg (fun z=> (Compact.fiber T z).val)
  change (Circle.exp (2*Real.pi*t.val))⁻¹=Circle.exp (2*Real.pi*(1-t.val))
  rw [←Circle.exp_neg,show 2*Real.pi*(1-t.val)=2*Real.pi + -(2*Real.pi*t.val) by ring]
  simp

def invariant {K : ClassicalKnot} (T : Compact.Tube K) :
    Compact.invariant (tube T) ≃ₗ[LaurentPolynomial ℤ] InverseInvariant T :=
  (word T) ▸ Compact.congrInvariant (group T) (Compact.word (tube T))

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.degree
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.reversed
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.tube
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.exterior_eq
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.group
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.word
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Receiver.invariant
