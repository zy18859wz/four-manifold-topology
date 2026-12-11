import SurfaceConcordance.SumSheets
import SurfaceConcordance.CoverComparison

/-! Based maps between universal covers, equivariant for the induced
homomorphism. The deck action is normalized by reversed loops. -/
noncomputable section
namespace SurfaceConcordance.Equivariant
open Topology Sum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S}
    (f : C(S,X)) (T : SubgroupCover v ⊥) (C : SubgroupCover (f v) ⊥)

theorem trivial_projection (g : FundamentalGroup T.Total T.point) :
    FundamentalGroup.map T.projection T.point g = 1 := by
  rcases T with @⟨E,t,pc,p,hp,y,hy,im⟩
  subst v
  have h : FundamentalGroup.mapOfEq p (rfl : p y = p y) g ∈
      (FundamentalGroup.mapOfEq p (rfl : p y = p y)).range := ⟨g,rfl⟩
  rw [im,Subgroup.mem_bot] at h
  rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl] at h
  exact h

theorem trivial_composite (g : FundamentalGroup T.Total T.point) :
    FundamentalGroup.map (f.comp T.projection) T.point g = 1 := by
  have e : FundamentalGroup.map (f.comp T.projection) T.point g =
      FundamentalGroup.map f (T.projection T.point) (FundamentalGroup.map T.projection T.point g) := by
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    rw [← show FundamentalGroup.fromPath ⟦p⟧ = g from congrArg FundamentalGroup.fromPath hp]
    rfl
  rw [e,trivial_projection,map_one]

theorem based_map [LocallyPathConnectedSpace S] :
    ∃! F : C(T.Total,C.Total), F T.point = C.point ∧
      (C.projection : C.Total → X) ∘ F = f.comp T.projection := by
  letI := T.total_locallyPathConnected
  apply C.covering.existsUnique_continuousMap_lifts_of_range_le
    (f := f.comp T.projection) (a₀ := T.point) (C.over.trans (congrArg f T.over.symm))
  rintro _ ⟨g,rfl⟩
  rw [trivial_composite]; exact Subgroup.one_mem _

variable {T C} (t : Deck T) (d : Deck C) (F : C(T.Total,C.Total))
    (base : F T.point = C.point) (proj : ∀ z, C.projection (F z) = f (T.projection z))
include base proj

theorem transport (p : Path.Homotopic.Quotient v v) :
    F (T.covering.monodromy p ⟨T.point,T.over⟩).val =
      (C.covering.monodromy (p.map f) ⟨C.point,C.over⟩).val := by
  obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let l := T.covering.liftPath a T.point (a.source.trans T.over.symm)
  have lifts : (T.projection : T.Total → S) ∘ l = a := T.covering.liftPath_lifts _ _ _
  have ini : l 0 = T.point := T.covering.liftPath_zero _ _ _
  change F (l 1) = (C.covering.monodromy ⟦a.map f.continuous⟧ ⟨C.point,C.over⟩).val
  symm
  apply C.covering.monodromy_eq_apply_one (Γ := F.comp l)
  · funext r
    exact (proj (l r)).trans (congrArg f (congrFun lifts r))
  · exact (congrArg F ini).trans base

theorem map_commutes (g : FundamentalGroup S v) (z : T.Total) :
    F (t.move g z) = d.move (FundamentalGroup.map f v g) (F z) := by
  apply congrFun (C.covering.eq_of_comp_eq (F.continuous.comp (t.move g).continuous)
    ((d.move (FundamentalGroup.map f v g)).continuous.comp F.continuous) _ T.point _) z
  · funext u
    change C.projection (F (t.move g u)) = C.projection (d.move _ (F u))
    rw [proj,t.over,d.over,proj]
  · change F (t.move g T.point) = d.move _ (F T.point)
    rw [t.start,base,d.start,← map_inv]
    exact transport f F base proj (g⁻¹).toPath

end SurfaceConcordance.Equivariant
