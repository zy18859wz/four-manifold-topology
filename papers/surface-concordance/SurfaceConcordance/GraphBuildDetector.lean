import SurfaceConcordance.GraphBuildDouble

/-! The dihedral quotient of the fundamental group of the actual double.
A real transverse coordinate on the thickening ensures its loops have
zero winding about the horizontal generator of the twisted bundle. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set MulOpposite
open Klein (V torus base U origin piV K)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem detect_torus (γ : Path base base) (p : C(I,ℝ)) (q : C(I,Cycle))
    (p₀ : p 0 = 0) (p₁ : p 1 = 0) (q₀ : q 0 = 0) (q₁ : q 1 = 0)
    (h : ∀ t, γ t = torus (ang (p t),q t)) :
    Klein.detect (FundamentalGroup.fromPath ⟦γ⟧) = 1 := by
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  have src : q 0 = ((0:ℝ):Cycle) := q₀.trans (by simp)
  let a := cov.liftPath q 0 src
  have az : a 0 = 0 := cov.liftPath_zero q 0 src
  have lift (t) : ((a t : ℝ):Cycle) = q t := congrFun (cov.liftPath_lifts q 0 src) t
  obtain ⟨j,hj⟩ := Klein.congruent (y:=0) ((lift 1).trans (q₁.trans (by simp)))
  rw [add_zero] at hj
  let Γ : C(I,U) := ⟨fun t => ((0,p t),2*a t),by fun_prop⟩
  let g : K := ⟨0,2*j⟩
  have desc : piV ∘ Γ = γ := by
    funext t
    rw [h]
    change torus (ang (p t),((2*a t/2:ℝ):Cycle)) = torus _
    rw [show 2*a t/2 = a t by ring,lift]
  have start : Γ 0 = origin := by simp [Γ,az,p₀,origin]
  have finish : Γ 1 = g • origin := by
    change ((0,p 1),2*a 1) = Klein.act g origin
    have even : (2*j)%2 = 0 := by omega
    simp [Klein.act,g,origin,p₁,even,hj]
  have e : Klein.piEquiv (FundamentalGroup.fromPath ⟦γ⟧) = op g :=
    Klein.quotient_cover.fundamentalGroupToMulOpposite_apply_mk_eq
      (e:=⟨origin,rfl⟩) (γ:=γ) (Γ:=Γ) desc start finish
  change Klein.dihedral 0 (Klein.piEquiv (FundamentalGroup.fromPath ⟦γ⟧)).unop⁻¹ = _
  rw [e,unop_op,map_inv]
  have d : Klein.dihedral 0 g = 1 := by
    have even : (2*j)%2 = 0 := by omega
    change (if (2*j)%2 = 0 then DihedralGroup.r ((0:ℤ):ZMod 0) else
      DihedralGroup.sr (-((0:ℤ):ZMod 0))) = 1
    rw [ite_eq_left even,Int.cast_zero,DihedralGroup.r_zero]
  rw [d,inv_one]

theorem detector_surj : Function.Surjective detector := by
  have reflection (n : ℤ) : detector (coreN (-n)) = DihedralGroup.sr (n:=0) n := by
    rw [detector_core,neg_neg]
  rintro (n|n)
  · refine ⟨coreN (-0) * coreN (-n),?_⟩
    rw [map_mul,reflection,reflection,DihedralGroup.sr_mul_sr]
    exact congrArg DihedralGroup.r (sub_zero _)
  · exact ⟨_,reflection n⟩

def thickGroup : Subgroup (FundamentalGroup N baseN) :=
  (FundamentalGroup.mapOfEq includeQ basepoint).range

theorem thick_kernel : thickGroup ≤ detector.ker := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective x.asHom
  have ex : x = FundamentalGroup.fromPath ⟦a⟧ := CategoryTheory.End.ext ha.symm
  change detector (FundamentalGroup.mapOfEq includeQ basepoint x) = 1
  rw [ex,FundamentalGroup.mapOfEq_apply]
  let γ := ((a.map includeQ.continuous).cast basepoint.symm basepoint.symm).map retractV.continuous
  let p : C(I,ℝ) := ⟨fun t => transverse (a t).1,transverse.continuous.comp a.continuous.fst⟩
  let q : C(I,Cycle) :=
    ⟨fun t => longitudinal (a t).1,longitudinal.continuous.comp a.continuous.fst⟩
  have r : transverse baseQ.1 = 0 := by
    change transverse (annular pole) = 0
    rw [transverse_annular]
    change ((1:ℝ)/2 - 1/2)/4 = 0
    norm_num
  have u : longitudinal baseQ.1 = 0 := rfl
  exact detect_torus γ p q
    (by change transverse (a 0).1 = 0; rw [a.source,r])
    (by change transverse (a 1).1 = 0; rw [a.target,r])
    (by change longitudinal (a 0).1 = 0; rw [a.source,u])
    (by change longitudinal (a 1).1 = 0; rw [a.target,u])
    (fun _ => rfl)

def along : Path baseQ baseQ where
  toFun t := topAnn (Concat.mid,ang t)
  continuous_toFun := topAnn.continuous.comp (by fun_prop)
  source' := by
    change topAnn (Concat.mid,((0:ℝ):Cycle)) = topAnn (Concat.mid,0)
    rw [AddCircle.coe_zero]
  target' := by
    change topAnn (Concat.mid,((1:ℝ):Cycle)) = topAnn (Concat.mid,0)
    rw [show ((1:ℝ):Cycle) = 0 by simp]

theorem boundary_in_thick : boundaryN ∈ thickGroup := by
  refine ⟨FundamentalGroup.fromPath ⟦along⟧,?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  let b := (Klein.projected (g:=Klein.boundaryMotion) Klein.rimLift).map includeV.continuous
  have h : (along.map includeQ.continuous).cast basepoint.symm basepoint.symm = b := by
    ext t
    change includeQ (topAnn (Concat.mid,ang t)) = includeV (piV (Klein.rimLift t))
    rw [Klein.rimLift_band 0]
    exact (identified_rim 0 (ang t)).symm
  exact congrArg Path.Homotopic.Quotient.mk h

theorem coordinates {H : Subgroup (FundamentalGroup N baseN)}
    (le : H ≤ thickGroup) (hb : boundaryN ∈ H) (n : ℤ) :
    reverseLabel H (label H (coreN n)) = label H (coreN n) ∧
    label H (coreN n) ≠ label H 1 := by
  refine ⟨selfDual_of_square_mem H _ (by rw [coreN_squared]; exact hb),?_⟩
  intro e
  have a := GraphGroup.image_eq_of_label_eq detector (le.trans thick_kernel) e
  rw [detector_core,map_one,DihedralGroup.one_def] at a
  contradiction

def index (H : Subgroup (FundamentalGroup N baseN))
    (le : H ≤ thickGroup) (hb : boundaryN ∈ H) (n : ℤ) : Coordinate H :=
  ⟨label H (coreN n),coordinates le hb n⟩

theorem index_inj (H : Subgroup (FundamentalGroup N baseN))
    (le : H ≤ thickGroup) (hb : boundaryN ∈ H) : Function.Injective (index H le hb) := by
  intro i j e
  have eq : label H (coreN i) = label H (coreN j) := congrArg Subtype.val e
  have a := GraphGroup.image_eq_of_label_eq detector (le.trans thick_kernel) eq
  rw [detector_core,detector_core] at a
  exact neg_injective (DihedralGroup.sr.inj a)

theorem thick_coordinates : Function.Injective (index thickGroup le_rfl boundary_in_thick) :=
  index_inj _ _ _
end SurfaceConcordance.GraphBuild


