import SurfaceConcordance.GlueCollar
import SurfaceConcordance.GlueNeck

/-! From an ordinary closed-ball gluing to the open pieces of Proposition 6.2.
Neither a choice of collar nor paths through the old piece are input data. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H W]

def piece {w : W} {U : Set W} (op : IsOpen U) (con : ConnectedSpace U)
    (v : U) (access : Path w v.val) : Piece W w :=
  let _ : ChartedSpace H U := TopologicalSpace.Opens.instChartedSpace ⟨U,op⟩
  let _ := con
  { U := U
    op := op
    v := v
    access := access
    connected := chart_pathConnected J
    localPath := chart_locallyPathConnected J
    semi := chart_semilocallySimplyConnected J }

variable {ι : Type} [Finite ι] {A : Type u} [TopologicalSpace A]
    {D : Disks 4 ι X} (E : Extension D) (φ : ι → Rim ≃ₜ Rim)
    [T2Space X] [ConnectedSpace X]

include E in
theorem pieceConnected {V : Type u} [TopologicalSpace V]
    (Q : Joined (D.face φ) (B:=fun _ => Arm) (fun _ => lip) V) : ConnectedSpace V := by
  let _ := E.connected
  let _ := armConnected
  let _ := rimConnected
  exact Q.connected

include E in
theorem makeFill [PathConnectedSpace X] {w : W} (U : Piece W w) (x : X)
    (Q : Joined (D.face φ) (B:=fun _ => Arm) (fun _ => lip) U.U)
    {k : ℕ} (hk : Nat.card ι = k) :
    ∃ M : Fill U X x k, ∀ y, M.j (Q.base y) = y.val := by
  obtain ⟨h,hb,-⟩ := Q.compare ((E.restore φ).patch.pasting (shells φ))
  let V := E.punctured φ
  let j : U.U → X := Subtype.val ∘ h
  have op : IsOpen V := (E.restore φ).region_open (shells φ)
  have oj : IsOpenEmbedding j := op.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  have je : (range j)ᶜ = Vᶜ := by
    unfold j
    rw [h.surjective.range_comp,Subtype.range_val]
    rfl
  have fin : Vᶜ.Finite := by
    rw [show Vᶜ = _ from E.punctures φ]
    exact finite_range _
  refine ⟨⟨⟨j,oj.continuous⟩,oj,PathConnectedSpace.somePath _ _,je.symm ▸ fin,?_,?_⟩,?_⟩
  · exact (congrArg Set.ncard je).trans ((E.card φ).trans hk)
  · exact fun p hp => E.interior φ p (show p ∈ Vᶜ from je ▸ (show p ∈ (range j)ᶜ from hp))
  · exact fun y => congrArg Subtype.val (hb y)

end SurfaceConcordance.Sum.Glue
