import SurfaceConcordance.CoverComparison
import SurfaceConcordance.GlueSixDouble
import SurfaceConcordance.GlueSixProduct
import SurfaceConcordance.MoveMark

/-! Odd double cosets separate actual ordered double pairs in a larger cover. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


theorem constant_on_label {G : Type*} [Group G] (H : Subgroup G) (χ : G →* Bit)
    (kill : H ≤ χ.ker) {x y : G} (h : label H x = label H y) : χ x = χ y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.eq.mp h
  simp only [map_mul,show χ a = 1 from kill ha,show χ b = 1 from kill hb,one_mul,mul_one]

section
open Band
variable {E T W : Type*} [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace W]
  [PathConnectedSpace E] [PathConnectedSpace T]
  (p : C(E,W)) (v : E) (q : C(T,W)) (j : C(E,T)) (comm : q.comp j = p)

theorem collapsed {y z : E} (e : p y = p z) (eq : j y = j z) :
    ∃ g : FundamentalGroup W (p v),
      label (pointedSubgroup p v) g = fiberPairLabel p v y z e ∧
      g ∈ (FundamentalGroup.mapOfEq q (show q (j v) = p v from DFunLike.congr_fun comm v)).range := by
  subst p
  let a := PathConnectedSpace.somePath v y
  let b := PathConnectedSpace.somePath v z
  let u := (a.map (q.comp j).continuous).cast rfl e.symm
  let r := b.map (q.comp j).continuous
  refine ⟨basedLoop u r,(project_label (q.comp j) e a b u r (fun _ => rfl) (fun _ => rfl)).symm,?_⟩
  have same := project_label (v:=j v) q (y:=j z) (z:=j z) rfl
    ((a.map j.continuous).cast rfl eq.symm) (b.map j.continuous) u r
    (fun _ => rfl) (fun _ => rfl)
  rw [fiberPairLabel_self] at same
  have he : FundamentalGroup.mapOfEq q (rfl : q (j v) = q (j v)) = FundamentalGroup.map q (j v) := by
    ext w
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [he]
  exact (label_identity_iff _ _).mp same.symm
end

section
variable {W : Type u} [TopologicalSpace W] [LocallyPathConnectedSpace W]
  {x : W} {H : Subgroup (FundamentalGroup W x)} (C : SubgroupCover x H)
  (χ : FundamentalGroup W x →* Bit) (kill : H ≤ χ.ker)
  (D : SubgroupCover x χ.ker)

include kill in
theorem factors :
    ∃ j : C(C.Total,D.Total),j C.point = D.point ∧ D.projection.comp j = C.projection := by
  letI := C.total_locallyPathConnected
  suffices ∃! j : C(C.Total,D.Total),j C.point = D.point ∧
      (D.projection : D.Total → W) ∘ j = C.projection by
    obtain ⟨j,hj,eq⟩ := this.exists
    exact ⟨j,hj,ContinuousMap.ext (congrFun eq)⟩
  apply D.covering.existsUnique_continuousMap_lifts_of_range_le (D.over.trans C.over.symm)
  rcases C with @⟨E,top,pc,p,hp,v,hv,im⟩
  subst x
  change (FundamentalGroup.map p v).range ≤ (FundamentalGroup.mapOfEq D.projection D.over).range
  have e : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [D.image_eq,← e,im]
  exact kill

include kill in
theorem odd_pair (j : C(C.Total,D.Total)) (hj : j C.point = D.point)
    (comm : D.projection.comp j = C.projection) {y z : C.Total} (e : C.projection y = C.projection z)
    (t : FundamentalGroup W x) (ht : χ t = oddBit)
    (lab : fiberPairLabel C.projection C.point y z e =
      label _ (C.over.symm ▸ t : FundamentalGroup W (C.projection C.point))) : j y ≠ j z := by
  intro eq
  obtain ⟨g,hg,hmem⟩ := collapsed C.projection C.point D.projection j comm e eq
  rcases C with @⟨E,top,pc,p,hp,v,hv,im⟩
  subst x
  have he : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
    ext w
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [he] at im
  have h : χ g = χ t := constant_on_label (pointedSubgroup p v) χ (le_trans (le_of_eq im) kill)
    (hg.trans lab)
  change j v = D.point at hj
  have mem (u : D.Total) (hu : u = D.point) (pr : D.projection u = p v)
      (hu' : g ∈ (FundamentalGroup.mapOfEq D.projection pr).range) : χ g = 1 := by
    subst u
    exact (show g ∈ χ.ker from D.image_eq ▸ hu')
  exact odd_ne (ht.symm.trans (h.symm.trans (mem _ hj _ hmem)))

end

end SurfaceConcordance.Sum.Glue.Six
