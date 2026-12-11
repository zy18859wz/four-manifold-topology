import SurfaceConcordance.SevenRotateMinimum
import SurfaceConcordance.Heil
import SurfaceConcordance.BlockAspherical

/-! Properness, nonnormality and equality of the actual based maps for all
members. The extra circle normalizes the surface subgroup in the product. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    {f : C(S,P)} {v : S}

theorem horizontal_normalizer (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v) :
    Subgroup.normalizer (baseGroup (zero f) v : Set _) =
      ((baseGroup f v).prod (⊤ : Subgroup (FundamentalGroup Ang 0))).map
        (assemble (zero f v)).toMonoidHom := by
  rw [horizontal_range,← Subgroup.map_normalizer_eq_of_bijective _
    (show Function.Bijective (assemble (zero f v)).toMonoidHom from (assemble _).bijective),
    ProductSubgroup.normalizer_prod_one,sn]

theorem horizontal_proper (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (t : FundamentalGroup P (f v)) (outside : t ∉ baseGroup f v) :
    baseGroup (zero f) v ≠ ⊤ ∧ ¬ (baseGroup (zero f) v).Normal := by
  constructor
  · intro h
    exact up_out f v outside (h ▸ Subgroup.mem_top _)
  · intro h
    have eq := (horizontal_normalizer sn).symm.trans (Subgroup.normalizer_eq_top_iff.mpr h)
    let a : FundamentalGroup P (f v) × FundamentalGroup Ang 0 := (t,1)
    have ha : (assemble (zero f v)).toMonoidHom a ∈
        ((baseGroup f v).prod (⊤ : Subgroup (FundamentalGroup Ang 0))).map
          (assemble (zero f v)).toMonoidHom := by rw [eq]; exact Subgroup.mem_top _
    exact outside ((Subgroup.mem_map_iff_mem
      (show Function.Injective (assemble (zero f v)).toMonoidHom from (assemble _).injective)).mp ha).1

variable [ChartedSpace (Euc 2) S] [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 3) P]
attribute [local instance] productAtlas

theorem common_group (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ n, (B n).Smooth)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (zero f))
    (v : S) (away : ∀ n, v ∉ (B n).active)
    (pi : Function.Injective (FundamentalGroup.map f v))
    (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (t : FundamentalGroup P (f v)) (outside : t ∉ baseGroup f v) :
    Function.Injective (surfaceHom (zero f) v (Path.refl (zero f v))) ∧
    baseGroup (zero f) v ≠ ⊤ ∧ ¬ (baseGroup (zero f) v).Normal ∧
    ∀ L : Finset ℕ+, let a := constant_access B disj L sm ef (ContinuousMap.id _) v away
      (∀ r, a r = zero f v) ∧
      surfaceHom (member B L disj sm ef) v a =
        surfaceHom (zero f) v (Path.refl (zero f v)) ∧
      Function.Injective (FundamentalGroup.map (member B L disj sm ef) v) := by
  obtain ⟨proper,nn⟩ := horizontal_proper sn t outside
  exact ⟨horizontal_inj pi,proper,nn,fun L => ⟨fun _ => rfl,
    (hom_member B disj L sm ef (ContinuousMap.id _) v away).symm,
    member_pi B disj sm ef v away pi L⟩⟩

end SurfaceConcordance.GraphBuild.Separation.Rotate
