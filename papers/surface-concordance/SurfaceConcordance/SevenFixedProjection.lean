import SurfaceConcordance.GraphBuildProduct
import SurfaceConcordance.GlueSixUniform

/-! Identify the subgroup of the explicit pullback of the untwisted
annulus bundle times a circle by lifting an arbitrary loop. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set MulOpposite
open Sum.Glue.Six (productBit odd_ne)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fixedPoint : LiftN × Cycle := (liftV (unwind Klein.origin),0)

theorem untwisted_closed (k : Klein.K) :
    unwind (k • Klein.origin) = unwind Klein.origin ↔ k.j % 2 = 0 := by
  change unwind (Klein.act k Klein.origin) = _ ↔ _
  constructor
  · intro eq
    have h := congrArg (fun a : Untwisted => a.1.1) eq
    by_contra odd
    simp [unwind,Klein.act,Klein.origin,odd] at h
  · intro even
    have hj : k.j = 2 * (k.j/2) := by omega
    have he : (k.j:ℝ)/2 = ((k.j/2:ℤ):ℝ) := by
      have a := congrArg (fun i : ℤ => (i:ℝ)) hj
      push_cast at a
      linarith
    simp [Klein.act,unwind,Klein.origin,even,he,Klein.int_zero]

/-- For the concrete two-fold projection, a based loop closes upstairs
precisely when its dihedral image is a rotation. -/
theorem fixed_monodromy (γ : Path (baseN,(0:Cycle)) (baseN,0)) :
    product_cover.monodromy (Path.Homotopic.Quotient.mk γ) ⟨fixedPoint,rfl⟩ = ⟨fixedPoint,rfl⟩ ↔
      productBit (FundamentalGroup.fromPath ⟦γ⟧) = 1 := by
  let p : Path Klein.base Klein.base := (γ.map continuous_fst).map retractV.continuous
  let cov := Klein.quotient_cover.isCoveringMap
  let Γ := cov.liftPath p Klein.origin p.source
  have desc : Klein.piV ∘ Γ = p := cov.liftPath_lifts p Klein.origin p.source
  have start : Γ 0 = Klein.origin := cov.liftPath_zero p Klein.origin p.source
  obtain ⟨k,hk⟩ := (Klein.orbit_iff (Γ 1) Klein.origin).mp ((congrFun desc 1).trans p.target)
  have finish : Γ 1 = k • Klein.origin := hk.symm
  have e : Klein.piEquiv (FundamentalGroup.fromPath ⟦p⟧) = op k :=
    Klein.quotient_cover.fundamentalGroupToMulOpposite_apply_mk_eq
      (e:=⟨Klein.origin,rfl⟩) (γ:=p) (Γ:=Γ) desc start finish
  let L : C(I,LiftN × Cycle) :=
    ⟨fun t => (⟨((γ t).1,unwind (Γ t)),(congrFun desc t).symm⟩,(γ t).2),
      ((γ.continuous.fst.prodMk (unwind.continuous.comp Γ.continuous)).subtype_mk
        (fun t => (congrFun desc t).symm)).prodMk γ.continuous.snd⟩
  have fz : (γ 0).1 = baseN := congrArg Prod.fst γ.source
  have fo : (γ 1).1 = baseN := congrArg Prod.fst γ.target
  have sz : (γ 0).2 = 0 := congrArg Prod.snd γ.source
  have so : (γ 1).2 = 0 := congrArg Prod.snd γ.target
  have startL : L 0 = fixedPoint :=
    Prod.ext (Subtype.ext (Prod.ext fz (congrArg unwind start)))
      sz
  have m := product_cover.monodromy_eq_apply_one
    (Γ:=L) (γ:=γ) (e:=⟨fixedPoint,rfl⟩) rfl startL
  rw [Subtype.ext_iff, m]
  have close : L 1 = fixedPoint ↔ k.j % 2 = 0 := by
    rw [← untwisted_closed,← finish]
    exact ⟨fun h => congrArg (fun z : LiftN × Cycle => z.1.val.2) h,
      fun he => Prod.ext (Subtype.ext (Prod.ext fo he))
        so⟩
  change L 1 = fixedPoint ↔ Sum.Glue.Six.reflection (Klein.dihedral 0
    (Klein.piEquiv (FundamentalGroup.fromPath ⟦p⟧)).unop⁻¹) = 1
  rw [close,e,unop_op,map_inv,map_inv,inv_eq_one]
  change _ ↔ Sum.Glue.Six.reflection
    (if k.j%2 = 0 then DihedralGroup.r (k.i:ZMod 0) else .sr (-(k.i:ZMod 0))) = 1
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) odd_ne

theorem product_character :
    (FundamentalGroup.mapOfEq productProjection
      (rfl : productProjection fixedPoint = (baseN,0))).range = productBit.ker := by
  ext g
  rw [← Sum.Glue.Six.fixed_iff productProjection product_cover (x:=(baseN,0))
    ⟨fixedPoint,rfl⟩,MonoidHom.mem_ker]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [show g = FundamentalGroup.fromPath ⟦γ⟧ from CategoryTheory.End.ext hγ.symm]
  exact fixed_monodromy γ

abbrev fixedCharacterCover : SubgroupCover (baseN,(0:Cycle)) productBit.ker where
  Total := LiftN × Cycle
  projection := productProjection
  covering := product_cover
  point := fixedPoint
  over := rfl
  image_eq := product_character

end SurfaceConcordance.GraphBuild.Cyclic
