import SurfaceConcordance.BlockFold

/-! Incompressibility of both boundary components. The transverse fold
on the whole block replaces passage to the abstract quotient killing a. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def restA := (interior (range annular))ᶜ
instance restA_compact : CompactSpace ↥restA :=
  isCompact_iff_compactSpace.mp isOpen_interior.isClosed_compl.isCompact

def restMap : C(↥restA,Surface) := ⟨Subtype.val,continuous_subtype_val⟩
def levelMap (t : I) : C(Surface,M) :=
  attach.L.comp ((ContinuousMap.id _).prodMk (.const _ t))

theorem level_inj (t : I) : Function.Injective (levelMap t) := fun _ _ e =>
  congrArg Prod.fst (attach.inj_left e)

def otherMap : C(Ann,M) := attach.R.comp (torus.comp back)
theorem plus_paste : ∃ p : C(Surface,M),
    (∀ z, p (annular z) = otherMap z) ∧
    (∀ s ∈ restA, p s = levelMap 1 s) := by
  have cover (x : Surface) : x ∈ range annular ∨ x ∈ range restMap := by
    by_cases h : x ∈ interior (range annular)
    · exact .inl (interior_subset h)
    · exact .inr ⟨⟨x,h⟩,rfl⟩
  obtain ⟨c,_⟩ := surface_closed.2
  have matchR (z : Ann) (s : ↥restA) (e : annular z = restMap s) :
      otherMap z = (levelMap 1).comp restMap s := by
    have ht : z ∈ annulusEnds := by
      by_contra h
      apply s.property
      rw [External.annulus_interior ⟨c⟩ annular annular_closed.injective]
      exact ⟨z,h,e⟩
    change attach.R (torus (back z)) = levelMap 1 (restMap s)
    rw [← e,show back z = parallels z from Prod.ext (arcs_endpoint ht).symm rfl]
    exact (attach.joined z).symm
  obtain ⟨p,h,k⟩ := paste_ranges annular restMap annular_closed.injective
    Subtype.val_injective cover otherMap ((levelMap 1).comp restMap) matchR
  exact ⟨p,h,fun s hs => k ⟨s,hs⟩⟩

def plusMap := plus_paste.choose
theorem plus_band (x) : plusMap (annular x) = otherMap x := plus_paste.choose_spec.1 x
theorem plus_rest (s) (h : s ∈ restA) : plusMap s = levelMap 1 s := plus_paste.choose_spec.2 s h

theorem squash_comparison : squash.comp plusMap = levelMap 1 := by
  ext s
  by_cases h : s ∈ range annular
  · obtain ⟨x,rfl⟩ := h
    exact (congrArg squash (plus_band x)).trans (squash_other x)
  · exact congrArg squash (plus_rest s (fun k => h (interior_subset k)))

theorem plus_inj : Function.Injective plusMap := by
  intro x y e
  apply level_inj 1
  rw [← squash_comparison]
  exact congrArg squash e

theorem minus_eq : range (levelMap 0) = minus := by
  rw [minus,← lower_range,← range_comp]
  rfl

theorem plus_eq : range plusMap = plus := by
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    by_cases h : s ∈ range annular
    · obtain ⟨x,rfl⟩ := h
      exact .inr ⟨torus (back x),⟨back x,back_range ▸ mem_range_self x,rfl⟩,(plus_band x).symm⟩
    · have r : s ∈ restA := fun k => h (interior_subset k)
      exact .inl ⟨(s,1),⟨r,rfl⟩,(plus_rest s r).symm⟩
  · rintro (⟨⟨s,t⟩,⟨h,ht⟩,rfl⟩|⟨v,⟨a,ha,rfl⟩,rfl⟩)
    · have e : t = 1 := ht
      subst t
      exact ⟨s,plus_rest s h⟩
    · rw [← back_range] at ha
      obtain ⟨x,rfl⟩ := ha
      exact ⟨_,plus_band x⟩

theorem levels_disjoint : Disjoint (range (levelMap 0)) (range plusMap) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨x,e⟩
  have bad : levelMap 1 x = levelMap 0 s :=
    (DFunLike.congr_fun squash_comparison x).symm.trans (congrArg squash e)
  exact one_ne_zero (show (1:I) = 0 from congrArg Prod.snd (attach.inj_left bad))

theorem pi_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(X,Y)) (b : C(Y,Z)) (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.map (b.comp a) x p =
      FundamentalGroup.map b (a x) (FundamentalGroup.map a x p) := by
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.map_comp

theorem level_pi (t : I) (s : Surface) :
    Function.Injective (FundamentalGroup.map (levelMap t) s) := by
  let j : C(Surface,Q) := (ContinuousMap.id _).prodMk (.const _ t)
  have i := retract_loop j ContinuousMap.fst rfl s
  intro p q e
  change FundamentalGroup.map (attach.L.comp j) s p = FundamentalGroup.map (attach.L.comp j) s q at e
  rw [pi_comp,pi_comp] at e
  exact i (q_injective _ e)

theorem plus_pi (s : Surface) : Function.Injective (FundamentalGroup.map plusMap s) := by
  intro p q e
  apply level_pi 1 s
  rw [← squash_comparison,pi_comp,pi_comp,e]

/-- The two embeddings parametrize the actual entire boundary and
both are injective on fundamental groups at every basepoint. -/
theorem lemma_5_1 :
    OrientedBody M (range (levelMap 0) ∪ range plusMap) ∧
    range (levelMap 0) = minus ∧ range plusMap = plus ∧
    IsClosedEmbedding (levelMap 0) ∧ IsClosedEmbedding plusMap ∧
    Disjoint (range (levelMap 0)) (range plusMap) ∧
    (∀ s, Function.Injective (FundamentalGroup.map (levelMap 0) s)) ∧
    (∀ s, Function.Injective (FundamentalGroup.map plusMap s)) := by
  refine ⟨?_,minus_eq,plus_eq,(levelMap 0).continuous.isClosedEmbedding (level_inj 0),
    plusMap.continuous.isClosedEmbedding plus_inj,levels_disjoint,level_pi 0,plus_pi⟩
  rw [minus_eq,plus_eq]
  exact block_oriented
end SurfaceConcordance.GraphBuild
