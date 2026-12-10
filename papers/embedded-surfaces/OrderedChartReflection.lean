import ProductChartTurn

/-! A single singular five-simplex realizes the sign change of the
ordered local four-dimensional chart chain when the tangent axes are interchanged. -/
noncomputable section
open CategoryTheory Convexity Function Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn
open ChartLocalization
private def labels : Fin 6 → Fin 5 := ![0,1,2,1,3,4]
private def side (i : Fin 6) : Fin 5 → Fin 5 := labels ∘ i.succAbove
private theorem odd_side : side 1 = Equiv.swap (1 : Fin 5) 2 := by decide
private theorem id_side : side 3 = id := by decide
private theorem missing : ∀ i : Fin 6,i≠1 → i≠3 → ∃ j : Fin 5,∀ k,side i k≠j := by decide

private theorem weights_pos (w : Simplex 4) (h : simplexCoordinates w=0) (j : Fin 5) : 0<w.weights j := by
  have hs (i : Fin 4) : w.weights i.succ = 1/5 := by
    have e:= sub_eq_zero.mp (congrFun h i)
    norm_num at e ⊢
    exact e
  refine Fin.cases ?_ (fun i=>hs i ▸ (by norm_num)) j
  have tot : ∑ i,w.weights i=1 := by
    calc
      _ = w.weights.sum (fun _ r=>r) := (Finsupp.sum_fintype _ _ (fun _=>rfl)).symm
      _ = 1 := w.total
  rw [Fin.sum_univ_succ] at tot
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  norm_num at tot
  linarith

private theorem transposition (w : Simplex 4) :
    simplexCoordinates (w.map (Equiv.swap (1:Fin 5) 2)) = switch 2 (simplexCoordinates w) := by
  ext i
  let τ := Equiv.swap (1:Fin 5) 2
  have h (i : Fin 4) : τ ((Equiv.swap (0:Fin 4) 1 i).succ)=i.succ := by fin_cases i <;> decide
  have e := StdSimplex.weights_map_apply_of_injective τ.injective w (Equiv.swap (0:Fin 4) 1 i).succ
  rw [h] at e
  exact congrArg (fun x : ℝ=>x-1/(4+1:ℝ)) e

variable {Y : Type} [TopologicalSpace Y]
private def five (v : C(Four,Y)) : C(Simplex 5,Y) := (ordered v).comp ⟨StdSimplex.map labels,StdSimplex.continuous_map ℝ _⟩
private abbrev face (v : C(Four,Y)) (i : Fin 6) :=
  let X:=TopCat.of Y
  (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv _).symm (five v))

private theorem face_value (v : C(Four,Y)) (i : Fin 6) (w : Simplex 4) :
    (TopCat.of Y).toSSetObjEquiv _ (face v i) w = v (simplexCoordinates (w.map (side i))) := by
  change v (simplexCoordinates ((w.map i.succAbove).map labels))=_
  rw [← StdSimplex.map_comp]; rfl

private theorem face_one (v : C(Four,Y)) :
    face v 1=((TopCat.of Y).toSSetObjEquiv _).symm (ordered (v.comp (switch 2 : C(Four,Four)))) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,odd_side,transposition]; rfl

private theorem face_three (v : C(Four,Y)) :
    face v 3=((TopCat.of Y).toSSetObjEquiv _).symm (ordered v) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,id_side,StdSimplex.map_id]; rfl

private theorem disappears (v : C(Four,Y)) (hv : Injective v) (i : Fin 6) (h1 : i≠1) (h3 : i≠3) :
    ((ChartLocalization.puncture (v 0)).singularChainComplexπ R).f 4 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := by
  let X := TopCat.of Y
  let f := X.toSSetObjEquiv _ (face v i)
  obtain ⟨j,hj⟩ := missing i h1 h3
  have miss (w : Simplex 4) : f w≠v 0 := by
    intro e
    rw [show f w=v (simplexCoordinates (w.map (side i))) from face_value _ _ _] at e
    have pos := weights_pos _ (hv e) j
    have zero := (StdSimplex.mem_range_map_iff (side i) _).mp ⟨w,rfl⟩ j (by rintro ⟨k,hk⟩; exact hj k hk)
    exact (ne_of_gt pos) zero
  let P := ChartLocalization.puncture (v 0)
  let a : C(Simplex 4,P.snd) := ⟨fun z=>⟨f z,miss z⟩,f.continuous.subtype_mk miss⟩
  let L := P.singularChainComplexShortComplex R
  have eqn : L.f.f 4 (simplexChain a) = TauCeti.simplexChain (face v i) (1:ℤ) := by
    change ((TauCeti.singularChains ℤ).map P.map).f 4 (TauCeti.simplexChain _ _) = _
    rw [TauCeti.singularChains_map_f_simplexChain]
    apply congrArg (fun t=>TauCeti.simplexChain t (1:ℤ))
    apply (X.toSSetObjEquiv _).injective
    ext z; rfl
  change L.g.f 4 _ = 0
  apply (congrArg (fun t : L.X₂.X 4=>L.g.f 4 t) eqn).symm.trans
  rw [← ModuleCat.comp_apply,←HomologicalComplex.comp_f,L.zero]; rfl

/-- The two faces that contain the center have the same boundary sign.
Their sum represents zero in local homology. -/
theorem switch_reverses (Y : Type) [TopologicalSpace Y] : SwitchReverses Y := by
  intro v hv
  let P := ChartLocalization.puncture (v 0)
  let K := P.singularChainComplex R
  let j := P.singularChainComplexπ R
  let σ := ((TopCat.of Y).toSSetObjEquiv (.op (SimplexCategory.mk 5))).symm (five v)
  let w := v.comp (switch 2 : C(Four,Four))
  let cyc := orderedCycle w (hv.comp (switch 2).isOpenEmbedding).injective
  let old := orderedCycle v hv.injective
  change K.homologyπ 4 cyc = -K.homologyπ 4 old
  rw [←map_neg]
  apply (K.moduleCat_homologyπ_eq_iff (m:=5) (by simp) _ _).mpr
  refine ⟨-j.f 5 (TauCeti.simplexChain σ (1:ℤ)),?_⟩
  rw [map_neg,HomologicalComplex.Hom.comm_apply]
  change -j.f 4 (((TauCeti.singularChains ℤ).obj (TopCat.of Y)).d (4+1) 4 (TauCeti.simplexChain σ (1:ℤ))) = _
  rw [TauCeti.singularChains_d_simplexChain,map_sum]
  simp only [map_zsmul]
  change -(∑ i : Fin 6, ((-1:ℤ)^i.val) • j.f 4 (TauCeti.simplexChain (face v i) (1:ℤ))) = _
  have vanish (i : Fin 6) (h1 : i≠1) (h3 : i≠3) : j.f 4 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := disappears v hv.injective i h1 h3
  have expand (f : Fin 6 → K.X 4) : (∑ i,f i) = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
    simp [Fin.sum_univ_succ]
  rw [expand,vanish 0 (by decide) (by decide),vanish 2 (by decide) (by decide),
      vanish 4 (by decide) (by decide),vanish 5 (by decide) (by decide),face_one,face_three]
  change _ = K.iCycles 4 (orderedCycle w _) - K.iCycles 4 (-orderedCycle v _)
  have cw : K.iCycles 4 cyc = j.f 4 (simplexChain (ordered w)) := orderedCycle_val w _
  have co : K.iCycles 4 old = j.f 4 (simplexChain (ordered v)) := orderedCycle_val v _
  change _ = K.iCycles 4 cyc - K.iCycles 4 (-old)
  rw [map_neg,cw,co]
  change _ = j.f 4 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered w)) (1:ℤ)) - -j.f 4 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered v)) (1:ℤ))
  norm_num; abel

theorem sphere_globalLocal (k : ℕ) : GlobalLocal (k+1) (StandardSphere (k+1)) :=
  fun p=>(sphereAt k p).bijective

/-- A chart-positive turn for a freely chosen orientation of the
actual embedded surface and any specified orientation of the ambient manifold. -/
theorem turn_of_local_classes {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (q : S.carrier) (oX : Orientation 4 X.carrier)
    (su : ChartBasis 1 S.carrier) (sl : GlobalLocal 2 S.carrier)
    (xu : ChartBasis 3 X.carrier) (xl : GlobalLocal 4 X.carrier) :
    ∃ o : Orientation 2 S.carrier, ChartTurn (B.reorient o oX) q :=
  turn B q oX su sl xu xl (switch_reverses _)

end EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn.switch_reverses
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn.turn_of_local_classes
