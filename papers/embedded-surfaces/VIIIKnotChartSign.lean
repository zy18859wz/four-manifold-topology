import VIIIUniversalOrientation

/-! Changing orientation in the tangent line and in the normal two-plane
of a classical knot. A relative simplex in the next dimension gives the
sign in each case. The four-simplex interchanges the two *normal* axes. -/
noncomputable section
open CategoryTheory Convexity Function Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.KnotChartSign
open ChartLocalization LocalOrientation
abbrev Line := Fin 1 → ℝ
abbrev Space := Fin 3 → ℝ
def reverseLine := Homeomorph.neg Line
def swapNormal : Space ≃ₜ Space where
  toFun f i := f (Equiv.swap 1 2 i)
  invFun f i := f (Equiv.swap 1 2 i)
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  continuous_toFun := continuous_pi fun _=>continuous_apply _
  continuous_invFun := continuous_pi fun _=>continuous_apply _

private theorem center_weights {d : ℕ} (v : Simplex d) (h : simplexCoordinates v=0) (j : Fin (d+1)) :
    0 < v.weights j := by
  have eqn := (coordinate_embedding d).injective (show coordinate d v=coordinate d (center d) from h.trans (coordinate_center d).symm)
  rw [eqn]
  simp [center,StdSimplex.weights_barycenter_apply]
  positivity

private theorem select {k : ℕ} (o : Orientation (k+1) (StandardSphere (k+1)))
    (v : C(Fin (k+1)→ℝ,StandardSphere (k+1))) (hv : IsOpenEmbedding v) :
    orderedClass v hv.injective = sphereAt k _ (o 1) ∨ -orderedClass v hv.injective = sphereAt k _ (o 1) := by
  let b := LinearEquiv.ofBijective _ (chartBasis k _ v hv)
  let e := (o.trans (sphereAt k (v 0))).trans b.symm
  have unit : e 1=1 ∨ e 1= -1 := by
    apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=e.symm 1)
    calc
      e 1 * e.symm 1 = e.symm ((e 1) • (1:ℤ)) := by rw [map_smul]; rfl
      _ = 1 := by simp
  have b1 : b 1=orderedClass v hv.injective := LinearMap.toSpanSingleton_apply_one ..
  rcases unit with pos|neg
  · left
    exact b1.symm.trans ((congrArg b pos.symm).trans (b.apply_symm_apply _))
  · right
    rw [←b1,←map_neg]
    exact (congrArg b neg.symm).trans (b.apply_symm_apply _)

namespace Tangent
private def labels : Fin 3 → Fin 2 := ![0,1,0]
private def side (i : Fin 3) : Fin 2 → Fin 2 := labels ∘ i.succAbove
private theorem odd_side : side 0 = Equiv.swap (0 : Fin 2) 1 := by decide
private theorem id_side : side 2 = id := by decide
private theorem missing : ∀ i : Fin 3,i≠0 → i≠2 → ∃ j : Fin 2,∀ k,side i k≠j := by decide

private theorem transposition (w : Simplex 1) :
    simplexCoordinates (w.map (Equiv.swap (0:Fin 2) 1)) = reverseLine (simplexCoordinates w) := by
  ext i
  fin_cases i
  have e := StdSimplex.weights_map_apply_of_injective (Equiv.swap (0:Fin 2) 1).injective w 0
  change (w.map _).weights 1 = w.weights 0 at e
  change (w.map _).weights 1 - 1/(1+1:ℝ) = -(w.weights 1 - 1/(1+1:ℝ))
  have tot : w.weights 0+w.weights 1 = 1 := by
    rw [show (1:Fin 2) = (0:Fin 1).succ by decide]
    simpa only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using w.total_of_fintype
  rw [e]
  linarith

variable {Y : Type} [TopologicalSpace Y]
private def five (v : C(Line,Y)) : C(Simplex 2,Y) := (ordered v).comp ⟨StdSimplex.map labels,StdSimplex.continuous_map ℝ _⟩
private abbrev face (v : C(Line,Y)) (i : Fin 3) :=
  let X:=TopCat.of Y
  (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv _).symm (five v))

private theorem face_value (v : C(Line,Y)) (i : Fin 3) (w : Simplex 1) :
    (TopCat.of Y).toSSetObjEquiv _ (face v i) w = v (simplexCoordinates (w.map (side i))) := by
  change v (simplexCoordinates ((w.map i.succAbove).map labels))=_
  rw [← StdSimplex.map_comp]; rfl

private theorem face_one (v : C(Line,Y)) :
    face v 0=((TopCat.of Y).toSSetObjEquiv _).symm (ordered (v.comp (reverseLine : C(Line,Line)))) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,odd_side,transposition]; rfl

private theorem face_three (v : C(Line,Y)) :
    face v 2=((TopCat.of Y).toSSetObjEquiv _).symm (ordered v) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,id_side,StdSimplex.map_id]; rfl

private theorem disappears (v : C(Line,Y)) (hv : Injective v) (i : Fin 3) (h1 : i≠0) (h3 : i≠2) :
    ((ChartLocalization.puncture (v 0)).singularChainComplexπ R).f 1 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := by
  let X := TopCat.of Y
  let f := X.toSSetObjEquiv _ (face v i)
  obtain ⟨j,hj⟩ := missing i h1 h3
  have miss (w : Simplex 1) : f w≠v 0 := by
    intro e
    rw [show f w=v (simplexCoordinates (w.map (side i))) from face_value _ _ _] at e
    have pos := center_weights _ (hv e) j
    have zero := (StdSimplex.mem_range_map_iff (side i) _).mp ⟨w,rfl⟩ j (by rintro ⟨k,hk⟩; exact hj k hk)
    exact (ne_of_gt pos) zero
  let P := ChartLocalization.puncture (v 0)
  let a : C(Simplex 1,P.snd) := ⟨fun z=>⟨f z,miss z⟩,f.continuous.subtype_mk miss⟩
  let L := P.singularChainComplexShortComplex R
  have eqn : L.f.f 1 (simplexChain a) = TauCeti.simplexChain (face v i) (1:ℤ) := by
    change ((TauCeti.singularChains ℤ).map P.map).f 1 (TauCeti.simplexChain _ _) = _
    rw [TauCeti.singularChains_map_f_simplexChain]
    apply congrArg (fun t=>TauCeti.simplexChain t (1:ℤ))
    apply (X.toSSetObjEquiv _).injective
    ext z; rfl
  change L.g.f 1 _ = 0
  apply (congrArg (fun t : L.X₂.X 1=>L.g.f 1 t) eqn).symm.trans
  rw [← ModuleCat.comp_apply,←HomologicalComplex.comp_f,L.zero]; rfl

/-- The two faces that contain the center have the same boundary sign.
Their sum represents zero in local homology. -/
theorem reverses (v : C(Line,Y)) (hv : IsOpenEmbedding v) :
    orderedClass (v.comp (reverseLine : C(Line,Line))) (hv.comp reverseLine.isOpenEmbedding).injective =
      -orderedClass v hv.injective := by
  let P := ChartLocalization.puncture (v 0)
  let K := P.singularChainComplex R
  let j := P.singularChainComplexπ R
  let σ := ((TopCat.of Y).toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm (five v)
  let w := v.comp (reverseLine : C(Line,Line))
  let cyc := orderedCycle w (hv.comp (reverseLine).isOpenEmbedding).injective
  let old := orderedCycle v hv.injective
  change K.homologyπ 1 cyc = -K.homologyπ 1 old
  rw [←map_neg]
  apply (K.moduleCat_homologyπ_eq_iff (m:=2) (by simp) _ _).mpr
  refine ⟨j.f 2 (TauCeti.simplexChain σ (1:ℤ)),?_⟩
  rw [HomologicalComplex.Hom.comm_apply]
  change j.f 1 (((TauCeti.singularChains ℤ).obj (TopCat.of Y)).d (1+1) 1 (TauCeti.simplexChain σ (1:ℤ))) = _
  rw [TauCeti.singularChains_d_simplexChain,map_sum]
  simp only [map_zsmul]
  change (∑ i : Fin 3, ((-1:ℤ)^i.val) • j.f 1 (TauCeti.simplexChain (face v i) (1:ℤ))) = _
  have vanish (i : Fin 3) (h1 : i≠0) (h3 : i≠2) : j.f 1 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := disappears v hv.injective i h1 h3
  have expand (f : Fin 3 → K.X 1) : (∑ i,f i) = f 0+(f 1+(f 2)) := by simp [Fin.sum_univ_succ]
  rw [expand]
  rw [vanish 1 (by decide) (by decide),face_one,face_three]
  change _ = K.iCycles 1 (orderedCycle w _) - K.iCycles 1 (-orderedCycle v _)
  have cw : K.iCycles 1 cyc = j.f 1 (simplexChain (ordered w)) := orderedCycle_val w _
  have co : K.iCycles 1 old = j.f 1 (simplexChain (ordered v)) := orderedCycle_val v _
  change _ = K.iCycles 1 cyc - K.iCycles 1 (-old)
  rw [map_neg,cw,co]
  change _ = j.f 1 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered w)) (1:ℤ)) - -j.f 1 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered v)) (1:ℤ))
  norm_num
  abel


theorem positive (o : Orientation 1 (StandardSphere 1)) (v : C(Line,StandardSphere 1)) (hv : IsOpenEmbedding v) :
    PositiveChart o v ∨ PositiveChart o (v.comp (reverseLine : C(Line,Line))) := by
  rcases select o v hv with pos|neg
  · exact Or.inl ((positive_iff_local o v hv).2 pos)
  · exact Or.inr ((positive_iff_local o (v.comp (reverseLine : C(Line,Line))) (hv.comp reverseLine.isOpenEmbedding)).2 ((reverses v hv).trans neg))

end Tangent
namespace Normal
private def labels : Fin 5 → Fin 4 := ![0,1,2,3,2]
private def side (i : Fin 5) : Fin 4 → Fin 4 := labels ∘ i.succAbove
private theorem odd_side : side 2 = Equiv.swap (2 : Fin 4) 3 := by decide
private theorem id_side : side 4 = id := by decide
private theorem missing : ∀ i : Fin 5,i≠2 → i≠4 → ∃ j : Fin 4,∀ k,side i k≠j := by decide

private theorem transposition (w : Simplex 3) :
    simplexCoordinates (w.map (Equiv.swap (2:Fin 4) 3)) = swapNormal (simplexCoordinates w) := by
  ext i
  let τ := Equiv.swap (2:Fin 4) 3
  have h (i : Fin 3) : τ ((Equiv.swap (1:Fin 3) 2 i).succ)=i.succ := by fin_cases i <;> decide
  have e := StdSimplex.weights_map_apply_of_injective τ.injective w (Equiv.swap (1:Fin 3) 2 i).succ
  rw [h] at e
  exact congrArg (fun x : ℝ=>x-1/(3+1:ℝ)) e

variable {Y : Type} [TopologicalSpace Y]
private def five (v : C(Space,Y)) : C(Simplex 4,Y) := (ordered v).comp ⟨StdSimplex.map labels,StdSimplex.continuous_map ℝ _⟩
private abbrev face (v : C(Space,Y)) (i : Fin 5) :=
  let X:=TopCat.of Y
  (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv _).symm (five v))

private theorem face_value (v : C(Space,Y)) (i : Fin 5) (w : Simplex 3) :
    (TopCat.of Y).toSSetObjEquiv _ (face v i) w = v (simplexCoordinates (w.map (side i))) := by
  change v (simplexCoordinates ((w.map i.succAbove).map labels))=_
  rw [← StdSimplex.map_comp]; rfl

private theorem face_one (v : C(Space,Y)) :
    face v 2=((TopCat.of Y).toSSetObjEquiv _).symm (ordered (v.comp (swapNormal : C(Space,Space)))) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,odd_side,transposition]; rfl

private theorem face_three (v : C(Space,Y)) :
    face v 4=((TopCat.of Y).toSSetObjEquiv _).symm (ordered v) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext w
  rw [Equiv.apply_symm_apply,face_value,id_side,StdSimplex.map_id]; rfl

private theorem disappears (v : C(Space,Y)) (hv : Injective v) (i : Fin 5) (h1 : i≠2) (h3 : i≠4) :
    ((ChartLocalization.puncture (v 0)).singularChainComplexπ R).f 3 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := by
  let X := TopCat.of Y
  let f := X.toSSetObjEquiv _ (face v i)
  obtain ⟨j,hj⟩ := missing i h1 h3
  have miss (w : Simplex 3) : f w≠v 0 := by
    intro e
    rw [show f w=v (simplexCoordinates (w.map (side i))) from face_value _ _ _] at e
    have pos := center_weights _ (hv e) j
    have zero := (StdSimplex.mem_range_map_iff (side i) _).mp ⟨w,rfl⟩ j (by rintro ⟨k,hk⟩; exact hj k hk)
    exact (ne_of_gt pos) zero
  let P := ChartLocalization.puncture (v 0)
  let a : C(Simplex 3,P.snd) := ⟨fun z=>⟨f z,miss z⟩,f.continuous.subtype_mk miss⟩
  let L := P.singularChainComplexShortComplex R
  have eqn : L.f.f 3 (simplexChain a) = TauCeti.simplexChain (face v i) (1:ℤ) := by
    change ((TauCeti.singularChains ℤ).map P.map).f 3 (TauCeti.simplexChain _ _) = _
    rw [TauCeti.singularChains_map_f_simplexChain]
    apply congrArg (fun t=>TauCeti.simplexChain t (1:ℤ))
    apply (X.toSSetObjEquiv _).injective
    ext z; rfl
  change L.g.f 3 _ = 0
  apply (congrArg (fun t : L.X₂.X 3=>L.g.f 3 t) eqn).symm.trans
  rw [← ModuleCat.comp_apply,←HomologicalComplex.comp_f,L.zero]; rfl

/-- The two faces that contain the center have the same boundary sign.
Their sum represents zero in local homology. -/
theorem reverses (v : C(Space,Y)) (hv : IsOpenEmbedding v) :
    orderedClass (v.comp (swapNormal : C(Space,Space))) (hv.comp swapNormal.isOpenEmbedding).injective =
      -orderedClass v hv.injective := by
  let P := ChartLocalization.puncture (v 0)
  let K := P.singularChainComplex R
  let j := P.singularChainComplexπ R
  let σ := ((TopCat.of Y).toSSetObjEquiv (.op (SimplexCategory.mk 4))).symm (five v)
  let w := v.comp (swapNormal : C(Space,Space))
  let cyc := orderedCycle w (hv.comp (swapNormal).isOpenEmbedding).injective
  let old := orderedCycle v hv.injective
  change K.homologyπ 3 cyc = -K.homologyπ 3 old
  rw [←map_neg]
  apply (K.moduleCat_homologyπ_eq_iff (m:=4) (by simp) _ _).mpr
  refine ⟨j.f 4 (TauCeti.simplexChain σ (1:ℤ)),?_⟩
  rw [HomologicalComplex.Hom.comm_apply]
  change j.f 3 (((TauCeti.singularChains ℤ).obj (TopCat.of Y)).d (3+1) 3 (TauCeti.simplexChain σ (1:ℤ))) = _
  rw [TauCeti.singularChains_d_simplexChain,map_sum]
  simp only [map_zsmul]
  change (∑ i : Fin 5, ((-1:ℤ)^i.val) • j.f 3 (TauCeti.simplexChain (face v i) (1:ℤ))) = _
  have vanish (i : Fin 5) (h1 : i≠2) (h3 : i≠4) : j.f 3 (TauCeti.simplexChain (face v i) (1:ℤ))=0 := disappears v hv.injective i h1 h3
  have expand (f : Fin 5 → K.X 3) : (∑ i,f i) = f 0+(f 1+(f 2+(f 3+(f 4)))) := by simp [Fin.sum_univ_succ]
  rw [expand]
  rw [vanish 0 (by decide) (by decide),vanish 1 (by decide) (by decide),vanish 3 (by decide) (by decide),face_one,face_three]
  change _ = K.iCycles 3 (orderedCycle w _) - K.iCycles 3 (-orderedCycle v _)
  have cw : K.iCycles 3 cyc = j.f 3 (simplexChain (ordered w)) := orderedCycle_val w _
  have co : K.iCycles 3 old = j.f 3 (simplexChain (ordered v)) := orderedCycle_val v _
  change _ = K.iCycles 3 cyc - K.iCycles 3 (-old)
  rw [map_neg,cw,co]
  change _ = j.f 3 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered w)) (1:ℤ)) - -j.f 3 (TauCeti.simplexChain (((TopCat.of Y).toSSetObjEquiv _).symm (ordered v)) (1:ℤ))
  norm_num
  abel


theorem positive (o : Orientation 3 (StandardSphere 3)) (v : C(Space,StandardSphere 3)) (hv : IsOpenEmbedding v) :
    PositiveChart o v ∨ PositiveChart o (v.comp (swapNormal : C(Space,Space))) := by
  rcases select o v hv with pos|neg
  · exact Or.inl ((positive_iff_local o v hv).2 pos)
  · exact Or.inr ((positive_iff_local o (v.comp (swapNormal : C(Space,Space))) (hv.comp swapNormal.isOpenEmbedding)).2 ((reverses v hv).trans neg))

end Normal
end EmbeddedSurfaces.Geometry.KnotChartSign
#print axioms EmbeddedSurfaces.Geometry.KnotChartSign.Tangent.positive
#print axioms EmbeddedSurfaces.Geometry.KnotChartSign.Normal.positive
