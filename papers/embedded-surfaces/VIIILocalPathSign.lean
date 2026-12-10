import VIIILowerOrder

noncomputable section
open Set Function Topology CategoryTheory Convexity
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
open KnotClosure KnotChartSign ChartLocalization TauCeti.HurewiczOne
open private chain_test from PositiveChartLocalization

/-- An oriented chart interval followed by any return missing its center has
positive integral Hurewicz class on the oriented closed circle. -/
theorem local_path_sign {o : Orientation 1 S₁} (u : C(Line,S₁)) (pos : PositiveChart o u)
    (x y : S₁) (a : Path x y) (c : Path y x)
    (ha : ∀ t : I,a t=u ![t.val-1/2]) (hc : ∀ t,c t≠u 0) :
    H₁AddEquivHomology (TopCat.of S₁) (loopClass (a.trans c))=o 1 := by
  let Y:=TopCat.of S₁
  let P:=puncture (u 0)
  let C:=(TauCeti.singularChains ℤ).obj Y
  let l:=a.trans c
  let v:=P.singularChainComplexShortComplex R
  have eqn : a.toContinuousMap.comp (StdSimplex.homeomorphI : C(Simplex 1,I))=ordered u := by
    apply ContinuousMap.ext
    intro z
    change a (StdSimplex.homeomorphI z)=u (simplexCoordinates z)
    rw [ha]; congr 1
    ext i; fin_cases i; simp [simplexCoordinates,StdSimplex.homeomorphI_apply_coe]; norm_num
  have eChain : TauCeti.pathChain (X:=Y) ℤ a.toContinuousMap=simplexChain (ordered u) := by
    unfold TauCeti.pathChain TauCeti.TopCat.simplex₁
    rw [eqn]; rfl
  let off : C(I,P.snd):=⟨fun t=>⟨c t,hc t⟩,c.continuous.subtype_mk _⟩
  have offEq : v.f.f 1 (TauCeti.pathChain (X:=P.snd) ℤ off)=TauCeti.pathChain (X:=Y) ℤ c.toContinuousMap :=
    TauCeti.singularChains_map_f_pathChain _ _
  let cyc := C.moduleCatCyclesMk (TauCeti.pathChain (X:=Y) ℤ l.toContinuousMap) 0 (by simp)
    (mem_cycles₁_iff.mp (pathChain_mem_cycles₁ (X:=Y) l))
  have ez : C.iCycles 1 cyc=TauCeti.pathChain ℤ l.toContinuousMap:=by simp [cyc]
  have hom:=H₁AddEquivHomology_loopClass (X:=Y) l cyc ez
  obtain ⟨b,db⟩:=pathChain_add_sub_trans_mem_boundaries₁ (X:=Y) a c
  have part : C.iCycles 1 cyc=
      @HAdd.hAdd (C.X 1) (C.X 1) (C.X 1) _
        (@HAdd.hAdd (C.X 1) (C.X 1) (C.X 1) _ (simplexChain (ordered u)) (v.f.f 1 (TauCeti.pathChain (X:=P.snd) ℤ off))) (C.d 2 1 (-b)) := by
    rw [←eChain,offEq,ez,map_neg]
    change C.d 2 1 b=_ at db
    change _=_ + _ + -(C.d 2 1 b)
    rw [db]; abel
  obtain ⟨w,hw,hwH⟩:=(chain_test (n:=1) v (P.shortExact_singularChainComplexShortComplex R)
    (C.homologyπ 1 cyc) (simplexChain (ordered u))).mp ⟨cyc,_,_,rfl,part⟩
  have wc:=v.X₃.moduleCat_iCycles_injective 1 (hw.trans (orderedCycle_val u pos.1.injective).symm)
  apply (sphereAt 0 (u 0)).injective
  rw [sphereAt_apply,sphereAt_apply,hom,←(positive_iff_local o u pos.1).mp pos]
  rw [wc] at hwH
  exact hwH.symm
end EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection.local_path_sign
