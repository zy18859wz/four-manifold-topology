import EmbeddedSurfaces.Geometry.AnnularCutCover
import EmbeddedSurfaces.Geometry.RimBothFactors

/-! The nonpreferred star-cover letter goes through the unchanged outside
to the positive bank and returns across the physical rim annulus.
The normalized preferred access is constant, so based transport introduces
no additional conjugation. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1350000
namespace EmbeddedSurfaces.Geometry.AnnularCutTraversal
open Rim RimIncidence Rim.NormalUpdate Rim.RoofStep
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)

theorem embedding : IsOpenEmbedding (annulusSource c) := c.annulus.symm.toOpenPartialHomeomorph.isOpenEmbedding c.annulus_onto
private def axis : C(ℝ,F.surface.carrier) := (annulusSource c).comp ((ContinuousMap.const _ (1:Circle)).prodMk (.id _))
private def interval (a b : ℝ) : Path a b where
  toFun t := (1-t.val)*a+t.val*b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
private def radial (b : ℝ) : Path (0:ℝ) b where
  toFun t := t.val*b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

local notation "L" => -s.d-1
local notation "R" => s.d+1
local notation "q" => annulusSource c (1,L)
local notation "z" => annulusSource c (1,R)
variable (conn : IsPathConnected (AnnularCut.removed (annulusSource c) s.d)ᶜ)
abbrev diagram := AnnularCut.cover (annulusSource c) (embedding c) s.d s.hd.le conn
local notation "P" => diagram c s conn

private theorem access_of_out {y : F.surface.carrier} (hy : y∈(AnnularCut.removed (annulusSource c) s.d)ᶜ) :
    y∈access c s := by
  intro inA
  by_contra! h
  have h' : |(c.annulus y).2|<s.d := h
  exact hy ⟨c.annulus y,⟨mem_univ _,(abs_lt.mp h').1.le,(abs_lt.mp h').2.le⟩,c.annulus.left_inv inA⟩

private theorem axis_access (u : ℝ) (h : s.d≤|u|) : axis c u∈access c s := by
  intro _
  change s.d≤|(c.annulus (c.annulus.symm ((1:Circle),u))).2|
  exact (congrArg (fun v : Circle × ℝ => s.d≤|v.2|) (c.annulus.right_inv (show ((1:Circle),u)∈c.annulus.target by rw [c.annulus_onto]; trivial))).mpr h

private theorem compare (o : Arrow q z) (f : Arrow (axis c 0) q) (g : Arrow (axis c 0) z)
    (lead : Path q (entry c s 1)) (tail : Path (exitPoint c s 1) z)
    (A : Path q z) (ho : o=.mk A)
    (hf : f=.mk ((radial L).map (axis c).continuous))
    (hg : g=.mk ((radial R).map (axis c).continuous))
    (ha : lead=(interval L (-s.d)).map (axis c).continuous)
    (hb : tail=(interval s.d R).map (axis c).continuous) :
    toLoop ((o ▷ g.symm) ▷ ((.refl q) ▷ f.symm).symm) =
      (toLoop ((.mk (route c s 1 lead tail) : Arrow q z) ▷ (.mk A : Arrow q z).symm))⁻¹ := by
  have cross : crossing c s 1=(interval (-s.d) s.d).map (axis c).continuous := rfl
  have hReal : ((.mk (radial L) : Arrow (0:ℝ) L).symm ▷ .mk (radial R))=
      (.mk (interval L (-s.d)) ▷ .mk (interval (-s.d) s.d) ▷ .mk (interval s.d R)) := Subsingleton.elim .. 
  have mapped := congrArg (fun p : Arrow L R => p.map (axis c)) hReal
  simp only [map_trans,map_rev,←Path.Homotopic.Quotient.mk_map] at mapped
  rw [ho,hf,hg,ha,hb]
  apply toPathClass_injective
  simp only [toPathClass_inv,toPathClass_toLoop,route,Path.Homotopic.Quotient.mk_trans,cross,
    Path.Homotopic.Quotient.refl_trans,rev_rev]
  rw [← mapped]
  simp only [rev_trans,rev_rev,Path.Homotopic.Quotient.trans_assoc]

/-- Based witnesses for the inverse-cut formula. The outside connector
starts at height −d−1 and ends at d+1. The other two access paths join
these endpoints to the literal entry and exit of the replacement. -/
theorem itinerary_inside :
    ∃ (other : Path q z) (lead : Path q (entry c s 1)) (tail : Path (exitPoint c s 1) z),
      (∀ t, lead t∈range (annulusSource c)) ∧ (∀ t, other t∈access c s) ∧ (∀ t, lead t∈access c s) ∧ (∀ t, tail t∈access c s) ∧
      (P).stableLetter () true=(toLoop ((.mk (route c s 1 lead tail) : Arrow q z) ▷ (.mk other : Arrow q z).symm))⁻¹ := by
  let u := (P).leftPath () true
  let capt := _root_.Quotient.out u
  let other : Path q z := capt.map (into (P).U).continuous
  let lead : Path q (entry c s 1) := (interval L (-s.d)).map (axis c).continuous
  let tail : Path (exitPoint c s 1) z := (interval s.d R).map (axis c).continuous
  refine ⟨other,lead,tail,fun t => ⟨(1,interval L (-s.d) t),rfl⟩,fun t => access_of_out c s (capt t).property,?_,?_,?_⟩
  · intro t
    apply axis_access
    have e : interval L (-s.d) t≤ -s.d := by change (1-t.val)*(-s.d-1)+t.val*(-s.d)≤ -s.d; nlinarith [t.property.2]
    exact (show s.d ≤ -(interval L (-s.d) t) by linarith).trans (neg_le_abs _)
  · intro t
    apply axis_access
    have e : s.d ≤ interval s.d R t := by change s.d≤(1-t.val)*s.d+t.val*(s.d+1); nlinarith [t.property.1]
    exact e.trans (le_abs_self _)
  · let f := ((P).rightPath () false).map (into ((P).V ()))
    let h := ((P).rightPath () true).map (into ((P).V ()))
    have minus : ((P).leftPath () false).map (into (P).U)=.refl q := by
      change (Transport.normalizedPathClass (P).center (P).center).map (into (P).U)=_
      rw [Transport.normalizedPathClass_self,map_refl]
      rfl
    change toLoop ((((P).leftPath () true).map (into (P).U) ▷ h.symm) ▷ (((P).leftPath () false).map (into (P).U) ▷ f.symm).symm)=_
    rw [minus]
    apply compare c s _ f h lead tail other _ _ _ rfl rfl
    · change u.map (into (P).U)=_
      rw [show u=.mk capt from (_root_.Quotient.out_eq u).symm]
      rfl
    · rfl
    · rfl

/-- The same traversal, retaining the original interface. -/
theorem itinerary :
    ∃ (other : Path q z) (lead : Path q (entry c s 1)) (tail : Path (exitPoint c s 1) z),
      (∀ t, other t∈access c s) ∧ (∀ t, lead t∈access c s) ∧ (∀ t, tail t∈access c s) ∧
      (P).stableLetter () true=(toLoop ((.mk (route c s 1 lead tail) : Arrow q z) ▷ (.mk other : Arrow q z).symm))⁻¹ := by
  obtain ⟨o,l,r,_,a,b,h,e⟩ := itinerary_inside c s conn
  exact ⟨o,l,r,a,b,h,e⟩

end EmbeddedSurfaces.Geometry.AnnularCutTraversal
#print axioms EmbeddedSurfaces.Geometry.AnnularCutTraversal.itinerary

#print axioms EmbeddedSurfaces.Geometry.AnnularCutTraversal.itinerary_inside
