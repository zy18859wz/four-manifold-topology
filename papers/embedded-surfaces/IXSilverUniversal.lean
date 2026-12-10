import IXSilverPositive
import VIIIAxialOrientation
import VIIIDomain
import Batteries.Tactic.OpenPrivate

/-! Quantification over ordinary tubular choices in the realization theorem.
The existence of each full positive tubular choice comes from the actual
long-arc cap and the ambient isotopy, with its two chart orientations tested. -/
noncomputable section
open Function Set Topology Manifold
open scoped MatrixGroups Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Rim SeifertGeometry Kleinian PhaseVIII KnotChartSign
namespace Compact
open OrientedCap
open private append_chart from IXSilverCompact

/-- Compress the actual framed solid torus into its open interior,
then pull back along the parametrized pair equivalence. -/
theorem product_exists (disks : PalaisArc.Disks) (inv : InvarianceOfDomain) (K : ClassicalKnot) :
    Nonempty (ProductTube K.val) := by
  obtain ⟨W,h,F,_,pair,_,_⟩ := SourceDirection.presentation disks (round 0) K
  obtain ⟨b⟩ := exists_box F.tube
  let P := parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
  let j := solid b W F.puncturePoint F.ambientAxes
  let eqn := core_parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
  let k := j.comp TorusLevels.Tube.restrictInterior
  have inc : Injective TorusLevels.Tube.restrictInterior := fun x y e => Prod.ext
    (congrArg (fun t : Circle × Disk => t.1) e) (Subtype.ext (congrArg (fun t : Circle × Disk => t.2.val) e))
  have jk : Injective k := (solid_embedding b W F.puncturePoint F.ambientAxes).injective.comp inc
  have emb : IsOpenEmbedding k := IsOpenEmbedding.of_continuous_injective_isOpenMap k.continuous jk (solid_openness inv _ jk)
  let change := P.symm.prodCongr (Homeomorph.unitBall (E:=ℂ))
  let g : C(StandardSphere 1 × ℂ,StandardSphere 3) := ⟨fun v => h.symm (k (change v)),h.symm.toHomeomorph.continuous.comp (k.continuous.comp change.continuous)⟩
  have op : IsOpenEmbedding g := h.symm.toHomeomorph.isOpenEmbedding.comp (emb.comp change.isOpenEmbedding)
  let : Nonempty (StandardSphere 1 × ℂ) := ⟨(F.puncturePoint,0)⟩
  refine ⟨⟨op.toOpenPartialHomeomorph g,rfl,?_⟩⟩
  intro x
  change h.symm (j (P.symm x,⟨((Homeomorph.unitBall (0:ℂ)):ℂ),_⟩))=K.val x
  have zero : (⟨((Homeomorph.unitBall (0:ℂ)):ℂ), Metric.ball_subset_closedBall (Homeomorph.unitBall (0:ℂ)).property⟩:Disk)=origin := Subtype.ext Homeomorph.coe_unitBall_apply_zero
  rw [zero,←eqn (P.symm x)]
  change h.symm (W.val (P (P.symm x)))=_
  rw [P.apply_symm_apply,←pair,h.symm_apply_apply]

private def exchange : ℂ ≃ₜ ℂ := Rim.History.ProductChartTurn.normal.symm.trans
  ((Rim.History.ProductChartTurn.switch 0).trans Rim.History.ProductChartTurn.normal)

private theorem exchange_zero : exchange 0=0 := by
  have z := Rim.History.ProductChartTurn.normal.symm_apply_eq.mpr Rim.History.ProductChartTurn.normal_zero.symm
  change Rim.History.ProductChartTurn.normal (Rim.History.ProductChartTurn.switch 0 (Rim.History.ProductChartTurn.normal.symm 0))=0
  rw [z]
  exact Rim.History.ProductChartTurn.normal_zero

private def reflected {K : ClassicalKnot} (T : ProductTube K.val) : ProductTube K.val where
  chart := ((Homeomorph.refl _).prodCongr exchange).toOpenPartialHomeomorph.trans T.chart
  full := by simp [T.full]
  zero x := by change T.chart (x,exchange 0)=_; rw [exchange_zero,T.zero]

private theorem reflected_chart {K : ClassicalKnot} (T : ProductTube K.val) (u : C(Line,StandardSphere 1)) :
    chart (reflected T) u=(chart T u).comp (swapNormal : C(Space,Space)) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 1 2).surjective x
  change chart (reflected T) u (Fin.append a b)=chart T u (swapNormal (Fin.append a b))
  have equ : swapNormal (Fin.append a b)=Fin.append a (Rim.History.ProductChartTurn.switch 0 b) := by
    ext i; fin_cases i <;> rfl
  rw [equ,append_chart,append_chart]
  change T.chart (u a, Rim.History.ProductChartTurn.normal (Rim.History.ProductChartTurn.switch 0
    (Rim.History.ProductChartTurn.normal.symm (Rim.History.ProductChartTurn.normal b))))=_
  rw [Homeomorph.symm_apply_apply]

theorem orient {K : ClassicalKnot} (T : ProductTube K.val) : Nonempty (Tube K) := by
  have u0 : ∃ u : C(Line,StandardSphere 1), PositiveChart (round 0) u := by
    rcases Tangent.positive (round 0) _ (RoundOrientationChart.chart_embedding 1) with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨u,hu⟩ := u0
  have hv : IsOpenEmbedding (chart T u) := (T.chart.isOpenEmbedding T.full).comp
    ((hu.1.prodMap Rim.History.ProductChartTurn.normal.isOpenEmbedding).comp split.isOpenEmbedding)
  rcases Normal.positive (round 2) _ hv with h|h
  · exact ⟨⟨T,u,hu,h⟩⟩
  · exact ⟨⟨reflected T,u,hu,reflected_chart T u ▸ h⟩⟩

theorem exists_tube (disks : PalaisArc.Disks) (inv : InvarianceOfDomain) (K : ClassicalKnot) :
    Nonempty (Tube K) := (product_exists disks inv K).elim orient
end Compact

/-- The two assertions of Silver–Whitten for the ordinary compact exterior
and its Alexander invariant, independent of the choice of positively oriented
tubular coordinates on the given parametrized knots. -/
def UniversalRealization (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (Γ : Subgroup PSL(2,ℂ)),
    IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
      ∀ (T : Compact.Tube L) (S : Compact.Tube K),
        Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ interior T.product.exterior) ∧
        Nonempty (Compact.invariant T ≃ₗ[LaurentPolynomial ℤ] Compact.invariant S)

theorem geometric_of_universal (d : PalaisArc.Disks) (inv : InvarianceOfDomain) (M : ProjectiveChart)
    (h : UniversalRealization M) : GeometricRealization M := by
  intro K n
  obtain ⟨L,Γ,tf,pr,region,marks⟩ := h K n
  obtain ⟨T⟩ := Compact.exists_tube d inv L
  obtain ⟨S⟩ := Compact.exists_tube d inv K
  obtain ⟨E,i⟩ := marks T S
  exact ⟨L,T,S,Γ,tf,pr,E,region,i⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Compact.product_exists
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Compact.orient
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.Compact.exists_tube
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.UniversalRealization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.geometric_of_universal
