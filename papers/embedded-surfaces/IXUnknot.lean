import VIIIGeometricSeifert
import VIIICapOrientation
import VIIIUniversalOrientation
import VIIIClassicalSupply
import VIIIAlexanderCoinvariants
import EmbeddedSurfaces.Geometry.RimCapComparison

/-! The compactification of the straight line is smooth in both
stereographic charts. The punctured complement retracts to its meridian. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.Unknot
open Rim KnotChoice KnotChoice.PalaisArc KnotChoice.SeifertGeometry
open private south direction_ne from VIIIPoleArc
local instance sphereDimension {n : ℕ} : Fact (Module.finrank ℝ (Euclid (n+1))=n+1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem axes {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (e : A ≃L[ℝ] B) {u : A} {v : B} (hu : u≠0) (hv : v≠0) :
    ∃ f : A≃L[ℝ]B, f u=v := by
  let α := LinearMap.toSpanSingleton ℝ B (e u)
  let β := LinearMap.toSpanSingleton ℝ B v
  let a := LinearEquiv.ofInjective α (smul_left_injective ℝ (show e u≠0 by simpa using hu))
  let b := LinearEquiv.ofInjective β (smul_left_injective ℝ hv)
  obtain ⟨k, hk⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e.trans k.toContinuousLinearEquiv, ?_⟩
  simpa [a,b,α,β] using (hk (a 1)).symm

variable (p : StandardSphere 1) (q : StandardSphere 3)
variable (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice)
private abbrev F := KnotClosure.close p q L J straight

private theorem at_finite (t : ℝ) : F p q L J ((puncture p L).symm t)=(puncture q J).symm (straight t) := by
  have ne : (puncture p L).symm t≠p := by simpa using (puncture p L).map_target (x:=t) (by simp)
  simp [F,KnotClosure.close,ne,(puncture p L).right_inv (x:=t) (by simp)]

private theorem across (s : ℝ) : F p q L J (arc p L 1 s)=arc q J (straight 1) s := by
  by_cases hs : s=0
  · subst s; simp [F,KnotClosure.close]
  have nz : straight 1≠0 := by intro h; exact one_ne_zero (congrArg Prod.fst h : (1:ℝ)=0)
  have a:=arc_reciprocal p L one_ne_zero (inv_ne_zero hs)
  have b:=arc_reciprocal q J nz (inv_ne_zero hs)
  simp only [inv_inv,smul_eq_mul,mul_one] at a
  rw [a,at_finite,←inv_inv s,arc_reciprocal q J nz (inv_ne_zero hs),inv_inv]
  congr 1
  exact Prod.ext (by simp [straight]) (by simp [straight])

private theorem southArc {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : StandardSphere n) (A B : Euclid n≃L[ℝ]E) (d : E) (s : ℝ) :
    (puncture (-v) B).symm (s • B (direction v A d)) = arc v A d s := by
  change (stereographic' n (-v)).symm (B.symm (s • B (direction v A d))) =
    (stereographic' n (-v)).symm (s • direction v A d)
  rw [map_smul,ContinuousLinearEquiv.symm_apply_apply]

private theorem alternate : ∃ (A : Euclid 1≃L[ℝ]ℝ) (B : Euclid 3≃L[ℝ]Slice),
    ∀ s, F p q L J ((puncture (-p) A).symm s) = (puncture (-q) B).symm (straight s) := by
  have nz : straight 1≠0 := by intro h; exact one_ne_zero (congrArg Prod.fst h : (1:ℝ)=0)
  obtain ⟨A,ha⟩:=axes L (direction_ne p L one_ne_zero) one_ne_zero
  obtain ⟨B,hb⟩:=axes J (direction_ne q J nz) nz
  refine ⟨A,B,fun s => ?_⟩
  have a:=southArc p L A 1 s
  have b:=southArc q J B (straight 1) s
  rw [ha,smul_eq_mul,mul_one] at a
  rw [hb,show s • straight 1=straight s from Prod.ext (by simp [straight]) (by simp [straight])] at b
  rw [a,b,across]

/-- A chart in which the entire punctured map is literally the zero section. -/
private theorem immersion {f : StandardSphere 1→StandardSphere 3}
    (linear : ∀ s, f ((puncture p L).symm s)=(puncture q J).symm (straight s))
    (x : StandardSphere 1) (hx : x≠p) :
    IsImmersionAtOfComplement ℂ (𝓡 1) (𝓡 3) ∞ f x := by
  let a := stereographic' 1 p
  let b := stereographic' 3 q
  let linearAxes := (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans J.symm
  have src (y : StandardSphere 1) : y∈a.source ↔ y≠p := by simp [a]
  have inside (y : StandardSphere 1) (hy : y∈a.source) : f y∈b.source := by
    have h:=linear ((puncture p L) y)
    rw [(puncture p L).left_inv (by simpa using (src y).mp hy)] at h
    rw [h]
    change _∈(stereographic' 3 q).source
    have m := (puncture q J).map_target (x:=straight (puncture p L y)) (by simp)
    simpa using m
  apply IsImmersionAtOfComplement.mk_of_charts linearAxes a b ((src x).mpr hx) (inside _ ((src x).mpr hx))
    (IsManifold.subset_maximalAtlas (show a∈atlas (Euclid 1) _ from ⟨p,rfl⟩))
    (IsManifold.subset_maximalAtlas (show b∈atlas (Euclid 3) _ from ⟨q,rfl⟩))
    inside
  intro u hu
  have h:=linear (L u)
  change f (a.symm (L.symm (L u)))=b.symm (J.symm (straight (L u))) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  change b (f (a.symm u))=J.symm (straight (L u))
  rw [h,b.right_inv (by simp [b])]

theorem smooth : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (F p q L J) := by
  obtain ⟨A,B,neg⟩:=alternate p q L J
  have imm : IsImmersionOfComplement ℂ (𝓡 1) (𝓡 3) ∞ (F p q L J) := by
    intro x
    by_cases hx : x=p
    · subst x; exact immersion (-p) (-q) A B neg _ (ne_neg_of_mem_unit_sphere ℝ p)
    · exact immersion p q L J (at_finite p q L J) _ hx
  refine ⟨imm.isImmersion, (imm.isImmersion.contMDiff.continuous.isClosedEmbedding ?_).isEmbedding⟩
  intro x y eqn
  have atPole : F p q L J p=q := by simp [F,KnotClosure.close]
  have safe (z : StandardSphere 1) (hz : z≠p) : F p q L J z≠q := by
    have h:=at_finite p q L J (puncture p L z)
    rw [(puncture p L).left_inv (by simpa using hz)] at h
    rw [h]
    simpa using (puncture q J).map_target (x:=straight (puncture p L z)) (by simp)
  by_cases hx : x=p
  · subst x; by_contra hy; exact safe y (Ne.symm hy) (eqn.symm.trans atPole)
  by_cases hy : y=p
  · exact False.elim (safe x hx (eqn.trans (hy ▸ atPole)))
  apply (puncture p L).injOn (by simpa using hx) (by simpa using hy)
  have h (z : StandardSphere 1) (hz : z≠p) :
      (puncture q J) (F p q L J z)=straight (puncture p L z) := by
    simp [F,KnotClosure.close,hz,(puncture q J).right_inv (x:=straight (puncture p L z)) (by simp)]
  exact congrArg Prod.fst ((h x hx).symm.trans ((congrArg (puncture q J) eqn).trans (h y hy)))

/-- The specified compact smooth knot. -/
def knot : ClassicalKnot := ⟨F p q L J,smooth p q L J⟩

private theorem punctured : puncturedKnot (knot p q L J) p L J = straight := by
  have pole : (knot p q L J).val p = q := by simp [knot,F,KnotClosure.close]
  funext t
  rw [puncturedKnot,pole]
  change puncture q J (F p q L J ((puncture p L).symm t))=_
  rw [at_finite,(puncture q J).right_inv (by simp)]

/-- The complement of the closed compactified line is homotopy equivalent
to the actual complex unit circle via the normal direction. -/
def meridianEquivalence : ContinuousMap.HomotopyEquiv (OpenComplement (knot p q L J).val) Circle := by
  let e:=puncturedComplement (knot p q L J) p L J
  have eqn : (Set.range (puncturedKnot (knot p q L J) p L J))ᶜ = {x : Slice | x.2≠0} := by
    rw [punctured]
    ext x
    change (¬∃ t, straight t=x) ↔ x.2≠0
    constructor
    · intro h hz; exact h ⟨x.1,Prod.ext rfl hz.symm⟩
    · rintro h ⟨t,rfl⟩; exact h rfl
  let toShell := (Homeomorph.setCongr eqn).trans RimShell.straightEquiv.symm
  exact (e.symm.trans toShell).toHomotopyEquiv.trans (RimShell.coreEquiv 0 1 zero_lt_one zero_lt_one).symm

theorem cyclic (x : OpenComplement (knot p q L J).val) :
    Nonempty (Loops _ x ≃* Multiplicative ℤ) :=
  let E:=meridianEquivalence p q L J
  ⟨(RimIncidence.loopEquiv E x).trans (RimIncidence.winding (E x))⟩

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
theorem alexander_zero (P : MeridianCover (knot p q L J).val o₁ o₃) : Subsingleton P.AlexanderModule := by
  obtain ⟨e⟩:=cyclic p q L J P.basepoint
  have derived : P.traversalMarking.character.ker ≤ commutator P.TraversalGroup :=
    (P.coordinateCharacter_ker (MulEquiv.refl _)).le
  have all (a : P.traversalMarking.character.ker) : a=1 := by
    apply Subtype.ext
    apply e.injective
    exact (Group.Abelianization.commutator_le_ker e.toMonoidHom (derived a.property)).trans (map_one e).symm
  have zero (x : Alexander.Carrier P.traversalMarking) : x=0 := by
    obtain ⟨a,rfl⟩:=Alexander.ofKernel_surjective _ x
    rw [all a]; exact Alexander.ofKernel_one _
  exact ⟨fun x y=>P.alexanderComparison.injective ((zero _).trans (zero _).symm)⟩

/-- A zero module witness available for every choice of positive meridional
cover, with existence of such a cover on the actual round unknot. -/
theorem covered (disks : PalaisArc.Disks) :
    ∃ J : Covered (round 0) (round 2), Subsingleton J.cover.AlexanderModule := by
  let p : StandardSphere 1 := RoundOrientationChart.chart 1 0
  let q : StandardSphere 3 := RoundOrientationChart.chart 3 0
  let L : Euclid 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let B : Euclid 3 ≃L[ℝ] Slice := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  let positive:=KnotClosure.primitive (PalaisArc.parametrized_of_disks disks) (round 0) (round 2)
  obtain ⟨K,h⟩:=covered_of_meridian (round 0) (round 2) (ClassicalSupply.meridional positive) (knot p q L B)
  refine ⟨K,?_⟩
  have all : ∀ P : MeridianCover K.knot.val (round 0) (round 2), Subsingleton P.AlexanderModule := by
    rw [h]; exact alexander_zero p q L B
  exact all K.cover

end EmbeddedSurfaces.Geometry.PhaseIX.Unknot
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Unknot.smooth
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Unknot.cyclic
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Unknot.alexander_zero
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Unknot.covered
