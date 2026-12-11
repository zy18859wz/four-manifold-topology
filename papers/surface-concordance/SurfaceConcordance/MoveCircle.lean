import SurfaceConcordance.MovePatch
import SurfaceConcordance.AmbientInterior

/-! The entire deleted square and the unordered double locus of the
extended track, with or without the boundary inclusion. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
variable (B : Patch f) (c : Continuous B.move)

def finalMap : C(S,X) := ⟨fun z => B.move (z,1), c.comp (continuous_id.prodMk continuous_const)⟩

def track : Track f (B.finalMap c) where
  map := ⟨fun z => (B.move z,z.2),c.prodMk continuous_snd⟩
  bottom := by
    have e : ∀ᶠ t : I in 𝓝 0, (t:ℝ) < 1/8 :=
      continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by norm_num : ((0:I):ℝ) < 1/8))
    filter_upwards [e] with t ht z
    exact Prod.ext ((B.depends z t 0 ((collaredTime_initial ht.le).trans
      (collaredTime_initial (by norm_num)).symm)).trans (B.at_zero z)) rfl
  top := by
    have e : ∀ᶠ t : I in 𝓝 1, 7/8 < (t:ℝ) :=
      continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (by norm_num : 7/8 < ((1:I):ℝ)))
    filter_upwards [e] with t ht z
    exact Prod.ext (B.depends z t 1 ((collaredTime_final ht.le).trans
      (collaredTime_final (by norm_num)).symm)) rfl
  interior := fun _ _ a b => ⟨a,b⟩

theorem pair_iff (fi : Function.Injective f) (u v : S × I) :
    u ≠ v ∧ (B.track c).map u = (B.track c).map v ↔
      ∃ x, u = B.point x ∧ v = B.point (x+half) := by
  constructor
  · obtain ⟨z,t⟩ := u
    obtain ⟨w,r⟩ := v
    rintro ⟨n,e⟩
    have er : t = r := congrArg Prod.snd e
    subst r
    exact B.only_pair fi z w t (fun h => n (Prod.ext h rfl)) (congrArg Prod.fst e)
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨fun e => (B.on_pair x).1 (congrArg Prod.fst e),Prod.ext (B.on_pair x).2 rfl⟩

variable [T2Space S] (fi : Function.Injective f)

def ordered : UnitAddCircle ≃ₜ OrderedDouble (B.track c).map := by
  let e : UnitAddCircle → OrderedDouble (B.track c).map :=
    fun x => ⟨(B.point x,B.point (x+half)), (B.pair_iff c fi _ _).mpr ⟨x,rfl,rfl⟩⟩
  have ce : Continuous e := by unfold e point site; fun_prop
  have bij : Function.Bijective e := by
    constructor
    · intro x y h
      exact B.site_injective (congrArg (fun z => z.val.1.1) h)
    · rintro ⟨⟨u,v⟩,h⟩
      obtain ⟨x,rfl,rfl⟩ := (B.pair_iff c fi u v).mp h
      exact ⟨x,rfl⟩
  letI : T2Space (OrderedDouble (B.track c).map) := inferInstanceAs (T2Space {z : (S × I) × (S × I) // _})
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ bij) ce

theorem swap (x : UnitAddCircle) :
    B.ordered c fi (x+half) = (B.ordered c fi x).swap := by
  apply Subtype.ext
  change (B.point (x+half),B.point ((x+half)+half)) = (B.point (x+half),B.point x)
  rw [add_assoc,half_add_half,add_zero]

variable {W : Type*} [TopologicalSpace W] (i : C(X,W)) (hi : Function.Injective i)

def ambientOrdered : UnitAddCircle ≃ₜ OrderedDouble ((B.track c).intoAmbient i).map :=
  (B.ordered c fi).trans (orderedIntoAmbient i hi _)

theorem ambient_swap (x : UnitAddCircle) :
    B.ambientOrdered c fi i hi (x+half) = (B.ambientOrdered c fi i hi x).swap := by
  apply Subtype.ext
  change (B.point (x+half),B.point ((x+half)+half)) = (B.point (x+half),B.point x)
  rw [add_assoc,half_add_half,add_zero]

def unorderedOf {M Y : Type*} [TopologicalSpace M] {A : M → Y}
    (e : UnitAddCircle ≃ₜ OrderedDouble A) (sw : ∀ x, e (x+half) = (e x).swap) :
    UnorderedDouble A ≃ₜ UnitAddCircle := by
  let a := orderedParam cutoff_even cutoff_at_zero (r:=1) (ε:=1) (by norm_num) (by norm_num)
  let g := e.symm.trans a
  have hg (p : OrderedDouble A) : g p.swap = (g p).swap := by
    obtain ⟨x,rfl⟩ := e.surjective p
    rw [← sw]
    simpa only [g,Homeomorph.trans_apply, Homeomorph.symm_apply_apply,a] using
      orderedParam_swap cutoff_even cutoff_at_zero (r:=1) (ε:=1) (by norm_num) (by norm_num) x
  apply Homeomorph.trans _ (unorderedCircle cutoff_even cutoff_at_zero (r:=1) (ε:=1)
    (by norm_num) (by norm_num))
  apply Homeomorph.Quotient.congr (rX := OrderedDouble.unorderedRel _) (rY := OrderedDouble.unorderedRel _) g
  intro p q
  change (p=q ∨ p.swap=q) ↔ (g p=g q ∨ (g p).swap=g q)
  rw [← hg,g.injective.eq_iff,g.injective.eq_iff]

def unordered : UnorderedDouble (B.track c).map ≃ₜ UnitAddCircle :=
  unorderedOf (B.ordered c fi) (B.swap c fi)
end Patch
end SurfaceConcordance.Band


