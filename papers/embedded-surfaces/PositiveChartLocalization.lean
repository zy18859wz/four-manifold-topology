import EmbeddedSurfaces.Geometry.RoundOrientationChart
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-! Localization of the project's ordered chart simplex in the integral
singular homology of the punctured pair. -/
noncomputable section
open CategoryTheory Topology Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.ChartLocalization
abbrev R := ModuleCat.of ℤ ℤ
variable {Y : Type} [TopologicalSpace Y] {n : ℕ}

abbrev puncture (y : Y) : TopPair := TopPair.ofSubset (X := TopCat.of Y) {x | x ≠ y}

abbrev localH (p : Y) (i : ℕ) : ModuleCat ℤ := (puncture p).singularHomology R i

def ordered (u : C(Fin n → ℝ,Y)) : C(Simplex n,Y) :=
  u.comp ⟨simplexCoordinates,continuous_pi fun _ => (StdSimplex.continuous_weights_apply ℝ _).sub continuous_const⟩

private theorem chain_test (K : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ)) (ex : K.ShortExact)
    (h : K.X₂.homology n) (s : K.X₂.X n) :
    (∃ (z : K.X₂.cycles n) (a : K.X₁.X n) (b : K.X₂.X (n+1)),
      K.X₂.homologyπ n z = h ∧ K.X₂.iCycles n z = s + K.f.f n a + K.X₂.d (n+1) n b) ↔
    ∃ w : K.X₃.cycles n, K.X₃.iCycles n w = K.g.f n s ∧
        K.X₃.homologyπ n w = HomologicalComplex.homologyMap K.g n h := by
  have deg := (HomologicalComplex.shortExact_iff_degreewise_shortExact K).mp ex
  have zero (i : ℕ) (a : K.X₁.X i) : K.g.f i (K.f.f i a)=0 := by
    rw [← ModuleCat.comp_apply,← HomologicalComplex.comp_f,K.zero]; rfl
  constructor
  · rintro ⟨z,a,b,rfl,eqn⟩
    let v := HomologicalComplex.cyclesMap K.g n z
    let d := K.g.f (n+1) b
    refine ⟨v-K.X₃.toCycles (n+1) n d,?_,?_⟩
    · simp only [map_sub,v,d,HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
        HomologicalComplex.moduleCat_iCycles_toCycles_apply,eqn,map_add,zero,add_zero,
        HomologicalComplex.Hom.comm_apply]
      abel
    · rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,map_sub]
      have hb : K.X₃.homologyπ n (K.X₃.toCycles (n+1) n d)=0 := by
        rw [← ModuleCat.comp_apply,HomologicalComplex.toCycles_comp_homologyπ]; rfl
      rw [hb,sub_zero]
  · rintro ⟨w,hw,hcl⟩
    obtain ⟨z,hz⟩ := K.X₂.moduleCat_homologyπ_surjective n h
    rw [← hz,HomologicalComplex.moduleCat_homologyMap_homologyπ] at hcl
    obtain ⟨d,hd⟩ := (K.X₃.moduleCat_homologyπ_eq_iff (m:=n+1) (by simp) _ _).mp hcl.symm
    obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective _).mp (deg (n+1)).epi_g d
    change K.g.f (n+1) b=d at hb
    have ker : K.g.f n (K.X₂.iCycles n z-s-K.X₂.d (n+1) n b)=0 := by
      rw [map_sub,map_sub,← HomologicalComplex.Hom.comm_apply,hb,hd,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,hw,sub_self]
    obtain ⟨a,ha⟩ : ∃ a : K.X₁.X n,K.f.f n a=K.X₂.iCycles n z-s-K.X₂.d (n+1) n b :=
      (ShortComplex.moduleCat_exact_iff _).mp (deg n).exact _ ker
    refine ⟨z,a,b,hz,?_⟩
    rw [ha]; abel

/-- The chain definition tests equality of two classes in the actual
relative integral singular homology of the punctured pair. -/
theorem positive_iff (o : Orientation n Y) (u : C(Fin n → ℝ,Y)) :
    PositiveChart o u ↔ IsOpenEmbedding u ∧
    ∃ w : ((puncture (u 0)).singularChainComplex R).cycles n,
      ((puncture (u 0)).singularChainComplex R).iCycles n w =
        ((puncture (u 0)).singularChainComplexπ R).f n (simplexChain (ordered u)) ∧
      ((puncture (u 0)).singularChainComplex R).homologyπ n w =
        (puncture (u 0)).singularHomologyπ R n (o 1) := by
  let P := puncture (u 0)
  have test := chain_test (P.singularChainComplexShortComplex R)
    (P.shortExact_singularChainComplexShortComplex R) (o 1) (simplexChain (ordered u))
  constructor
  · rintro ⟨op,s,hs,z,a,b,hz,h⟩
    have equal : s=ordered u := ContinuousMap.ext hs
    exact ⟨op,test.mp ⟨z,a,b,hz,equal ▸ h⟩⟩
  · rintro ⟨op,h⟩
    exact ⟨op,ordered u,fun _=>rfl,test.mpr h⟩

/-- Positive-dimensional sphere homology localizes isomorphically at every
point, including degree one, by contractibility of the puncture. -/
def sphereAt (k : ℕ) (p : StandardSphere (k+1)) :
    Homology (k+1) (StandardSphere (k+1)) ≃ₗ[ℤ] ↑(localH p (k+1)) := by
  letI : ContractibleSpace (puncture p).snd := TauCeti.contractibleSpace_sphere_compl_singleton p
  exact (asIso ((puncture p).singularHomologyπ R (k+1))).toLinearEquiv

@[simp] theorem sphereAt_apply (k : ℕ) (p : StandardSphere (k+1)) (x) :
    sphereAt k p x=(puncture p).singularHomologyπ R (k+1) x := rfl

/-- A local generator represented by the ordered hemisphere simplex fixes
a unique round orientation. The premise refers only to relative chains
and relative homology at the chart centre. -/
theorem round_of_local_generator (k : ℕ) (u := RoundOrientationChart.chart (k+1))
    (hu : u=RoundOrientationChart.chart (k+1) := by rfl)
    (e : ℤ ≃ₗ[ℤ] ↑(localH (u 0) (k+1)))
    (w : ((puncture (u 0)).singularChainComplex R).cycles (k+1))
    (hw : ((puncture (u 0)).singularChainComplex R).iCycles (k+1) w =
      ((puncture (u 0)).singularChainComplexπ R).f (k+1) (simplexChain (ordered u)))
    (gen : ((puncture (u 0)).singularChainComplex R).homologyπ (k+1) w=e 1) :
    ∃! o : Orientation (k+1) (StandardSphere (k+1)), IsRoundOrientation o := by
  subst u
  let v := RoundOrientationChart.chart (k+1)
  let t := sphereAt k (v 0)
  let o := e.trans t.symm
  refine ⟨o,(RoundOrientationChart.round_iff _).2 ((positive_iff _ _).2
    ⟨RoundOrientationChart.chart_embedding _,w,hw,?_⟩),?_⟩
  · exact gen.trans (t.apply_symm_apply (e 1)).symm
  · intro b hb
    obtain ⟨_,b',hb',bc⟩ := (positive_iff _ _).mp ((RoundOrientationChart.round_iff b).mp hb)
    have same : b'=w := ((puncture (v 0)).singularChainComplex R).moduleCat_iCycles_injective _ (hb'.trans hw.symm)
    have atOne : b 1=o 1 := t.injective (bc.symm.trans (same ▸ gen) |>.trans (t.apply_symm_apply (e 1)).symm)
    apply LinearEquiv.toLinearMap_injective
    ext
    exact atOne

private theorem pos_weights {m : ℕ} (w : Simplex m) (h : simplexCoordinates w=0)
    (i : Fin (m+1)) : 0<w.weights i := by
  have hs (j : Fin m) : w.weights j.succ = 1/((m:ℝ)+1) :=
    sub_eq_zero.mp (congrFun h j)
  have pos : 0<1/((m:ℝ)+1) := by positivity
  refine Fin.cases ?_ (fun j=>hs j ▸ pos) i
  have tot : ∑ j,w.weights j = 1 := by
    calc
      _ = w.weights.sum (fun _ r=>r) := (Finsupp.sum_fintype _ _ (fun _=>rfl)).symm
      _ = 1 := w.total
  rw [Fin.sum_univ_succ] at tot
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  field_simp at tot pos
  nlinarith

private theorem face_zero (u : C(Fin (n+1)→ℝ,Y)) (inj : Function.Injective u)
    (i : Fin (n+2)) :
    let X := TopCat.of Y
    let σ := (X.toSSetObjEquiv _).symm (ordered u)
    let d := (TopCat.toSSet.obj X).δ i σ
    ((puncture (u 0)).singularChainComplexπ R).f n (TauCeti.simplexChain d (1:ℤ))=0 := by
  intro X σ d
  let f := X.toSSetObjEquiv _ d
  have miss (z) : f z≠u 0 := by
    intro e
    change u (simplexCoordinates (StdSimplex.map i.succAbove z)) = u 0 at e
    have hp := pos_weights _ (inj e) i
    rw [StdSimplex.weights_map_succAbove_self] at hp
    exact (lt_irrefl _ hp)
  let a : C(Simplex n,(puncture (u 0)).snd) := ⟨fun z=>⟨f z,miss z⟩,f.continuous.subtype_mk _⟩
  let P := puncture (u 0)
  let L := P.singularChainComplexShortComplex R
  have eqn : L.f.f n (simplexChain a) = TauCeti.simplexChain d (1:ℤ) := by
    change ((TauCeti.singularChains ℤ).map P.map).f n (TauCeti.simplexChain _ _) = _
    rw [TauCeti.singularChains_map_f_simplexChain]
    apply congrArg (fun t=>TauCeti.simplexChain t (1:ℤ))
    apply (X.toSSetObjEquiv _).injective
    ext z
    rfl
  change L.g.f n _ = 0
  apply (congrArg (fun v : L.X₂.X n=>L.g.f n v) eqn).symm.trans
  rw [← ModuleCat.comp_apply,←HomologicalComplex.comp_f,L.zero]
  rfl

/-- All faces of the ordered simplex miss the centre; it defines an actual
relative cycle in every positive dimension. -/
def orderedCycle (u : C(Fin (n+1)→ℝ,Y)) (hu : Function.Injective u) :
    ((puncture (u 0)).singularChainComplex R).cycles (n+1) := by
  let P:=puncture (u 0)
  let C:=P.singularChainComplex R
  refine C.moduleCatCyclesMk ((P.singularChainComplexπ R).f (n+1) (simplexChain (ordered u))) n (by simp) ?_
  rw [HomologicalComplex.Hom.comm_apply]
  change (P.singularChainComplexπ R).f n (((TauCeti.singularChains ℤ).obj (TopCat.of Y)).d (n+1) n (TauCeti.simplexChain _ _))=0
  rw [TauCeti.singularChains_d_simplexChain,map_sum]
  refine Finset.sum_eq_zero fun i _=>?_
  rw [map_zsmul]
  exact (congrArg (fun v : C.X n=>((-1:ℤ)^i.val) • v) (face_zero u hu i )).trans (zsmul_zero _)

theorem orderedCycle_val (u : C(Fin (n+1)→ℝ,Y)) (hu : Function.Injective u) :
    ((puncture (u 0)).singularChainComplex R).iCycles (n+1) (orderedCycle u hu) =
      ((puncture (u 0)).singularChainComplexπ R).f (n+1) (simplexChain (ordered u)) := by
  simp [orderedCycle]

/-- The local homology class of the ordered chart simplex. -/
def orderedClass (u : C(Fin (n+1)→ℝ,Y)) (hu : Function.Injective u) : localH (u 0) (n+1) :=
  ((puncture (u 0)).singularChainComplex R).homologyπ _ (orderedCycle u hu)

theorem positive_iff_local (o : Orientation (n+1) Y) (u : C(Fin (n+1)→ℝ,Y))
    (hu : IsOpenEmbedding u) :
    PositiveChart o u ↔ orderedClass u hu.injective = (puncture (u 0)).singularHomologyπ R _ (o 1) := by
  rw [positive_iff,and_iff_right hu]
  constructor
  · rintro ⟨w,hw,h⟩
    have eqn:= ((puncture (u 0)).singularChainComplex R).moduleCat_iCycles_injective _ (hw.trans (orderedCycle_val u hu.injective).symm)
    rw [eqn] at h
    exact h
  · exact fun h=>⟨_,orderedCycle_val u hu.injective,h⟩

/-- It suffices that integer multiples of the ordered local class give
unique coordinates on the local homology group. -/
theorem round_of_simplex_basis (k : ℕ)
    (basis : Function.Bijective (LinearMap.toSpanSingleton ℤ _ (orderedClass
      (RoundOrientationChart.chart (k+1)) (RoundOrientationChart.chart_embedding _).injective))) :
    ∃! o : Orientation (k+1) (StandardSphere (k+1)), IsRoundOrientation o := by
  let u := RoundOrientationChart.chart (k+1)
  let inj := (RoundOrientationChart.chart_embedding (k+1)).injective
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (orderedClass u inj)) basis
  apply round_of_local_generator k u rfl e (orderedCycle u inj) (orderedCycle_val u inj)
  exact (LinearMap.toSpanSingleton_apply_one ℤ _ _).symm

end EmbeddedSurfaces.Geometry.ChartLocalization
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.positive_iff
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.sphereAt
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.round_of_local_generator
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.orderedCycle
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.positive_iff_local
#print axioms EmbeddedSurfaces.Geometry.ChartLocalization.round_of_simplex_basis
