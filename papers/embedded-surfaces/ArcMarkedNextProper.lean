import ArcMarkedTwoSigns
import ArcMarkedSmoothHeight
import ArcMarkedCompactComparison

/-! A unique transverse meeting of two actual smooth surgery cores yields
a proper spanning arc with the required signed free class. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels RimIncidence
variable {S : ClosedOriented 2} (A D : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
  (hit : ∀ t,traversal (AnnularCut.core D.cylinder) t∈range (AnnularCut.core A.cylinder) ↔ t=u)
  {v : ℝ} (der : HasDerivAt (A.height (traversal (AnnularCut.core D.cylinder))) v (u:ℝ)) (nz : v≠0)

include left right hit der nz in
theorem next_proper_bounded (cap : ℝ) (hcap : 0<cap) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
        let c:=circuit B con (openSpan B con s)
        freeClass w=freeClass (toPathClass c) ∨ freeClass w=freeClass (toPathClass c⁻¹) := by
  obtain ⟨θ,ht⟩:=(hit u).mpr rfl
  have src : traversal (AnnularCut.core D.cylinder) u∈A.annulus.source :=
    ht ▸ A.annulus.map_target (A.full ▸ mem_univ (θ,(0:ℝ)))
  have em : IsEmbedding (AnnularCut.core D.cylinder) := D.cylinder_open.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))
  obtain ⟨r,hr,bound,s,he,inn,cls⟩:=proper_transverse_bounded A conn cap hcap _ em u left right hit (smooth_height A D u left right src) der nz
  refine ⟨r,hr,bound,s,he,inn,?_⟩
  dsimp only
  rw [show ((winding (1:Circle)).symm (.ofAdd 1))=toLoop (.mk Cutoff.turn) from
    ((winding (1:Circle)).symm_apply_eq).mpr Cutoff.winding_turn.symm]
  exact cls

include left right hit der nz in
theorem next_proper :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
        let c:=circuit B con (openSpan B con s)
        freeClass w=freeClass (toPathClass c) ∨ freeClass w=freeClass (toPathClass c⁻¹) := by
  obtain ⟨r,hr,_,s⟩:=next_proper_bounded A D conn u left right hit der nz 1 zero_lt_one
  exact ⟨r,hr,s⟩

include conn left right hit der nz in
/-- The residual geometric change of coordinates is needed only for proper
embedded arcs. Its existence at all cut widths yields the actual marked HNN
letter, whose unoriented free class is that of the positively parametrized
following core. No free-class or angular-access hypothesis is supplied. -/
theorem next_marked (n : ℕ) (hn : n≠0)
    (classification : ∀ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∀ s : Path (bank B false) (bank B true), IsEmbedding s →
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) →
        Nonempty (CompactComparison B s n)) :
    ∃ (r : ℝ) (hr : 0<r) (M : IntrinsicCut (A.scale r hr)),
      let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
      freeClass w=freeClass (toPathClass M.cut.crossing) ∨ freeClass w=freeClass (toPathClass M.cut.crossing⁻¹) := by
  obtain ⟨r,hr,s,emb,inn,cls⟩:=next_proper A D conn u left right hit der nz
  obtain ⟨M⟩:=classification r hr s emb inn
  refine ⟨r,hr,M.marking hn,?_⟩
  dsimp only at cls ⊢
  rw [M.crossing hn,inv_inv]
  exact cls.symm

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.next_proper
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.next_marked

#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.next_proper_bounded
