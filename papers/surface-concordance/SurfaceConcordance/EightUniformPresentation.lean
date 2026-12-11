import SurfaceConcordance.EightUniformArms
import SurfaceConcordance.EightUniformStar

/-! Open-piece presentation computed from the retained closed star.
Both comparison homotopies are part of the conclusion. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [ChartedSpace (Euc 4) W]
    {k : ℕ} {P : Fin k → Type} [∀ i, TopologicalSpace (P i)]
    {A : Disks 4 (Fin k) Z} {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    [T2Space Z] [PathConnectedSpace Z] [∀ i,T2Space (P i)] [∀ i,PathConnectedSpace (P i)]

theorem star_presentation (F : ClosedSum W A B φ) (E : Extension A) (T : ∀ i,Extension (B i))
    (o : A.remains) (z : Z) (p : ∀ i, P i) {d : C(W,Z)} (pin : StarPinch F d) :
    ∃ (Old : Subgroup (FundamentalGroup W (F.base o)))
      (M : Decomposition W (F.base o) Z z P p Old), Extends F o z p M ∧
      (d.comp (Sum.inclusion M.old.U)).Homotopic M.fillOld.j ∧
      ∀ i,∃ y : Z,(d.comp (Sum.inclusion (M.side i).U)).Homotopic (ContinuousMap.const _ y) := by
  let J := 𝓡 4
  let L := E.collar φ
  let R := arms T
  let hL := E.apart φ
  let Q := F.patch.pasting R
  let e : F.patch.region R := Q.base o
  let V : Piece W (F.base o) := piece J (F.region_open R) (pieceConnected E φ Q)
    e (Path.refl (F.base o))
  let _ : PathConnectedSpace V.U := V.connected
  let _ := rimConnected
  let y : Rim := Classical.arbitrary Rim
  let j (i : Fin k) : V.U := Q.base (A.face φ i y)
  let route (i) : Path V.v (j i) := PathConnectedSpace.somePath _ _
  have mem (i) : (j i).val ∈ F.outer L i := by
    change F.base (A.face φ i y) ∈ _
    rw [F.meet]
    exact F.in_outer _ _ _
  let Q' (i) := (F.turn i).pasting (L.single i)
  let U (i) : Piece W (F.base o) :=
    piece J (F.open_outer L hL i) (pieceConnected (T i) plain (Q' i))
      ⟨(j i).val,mem i⟩ (V.access.trans ((route i).map continuous_subtype_val))
  have via (i) : AccessVia V (U i) := ⟨(route i).map continuous_subtype_val,
    fun t => ((route i) t).property,rfl⟩
  obtain ⟨f,hf⟩ := makeFill E φ V z Q (Nat.card_fin k)
  choose g hg using fun i => makeFill (T i) plain (U i) (p i) (Q' i) Nat.card_unique
  let M : Decomposition W (F.base o) Z z P p V.K :=
    ⟨V,U,F.entire L R,F.apart_outer L hL,via,F.neck L R,f,g,rfl⟩
  refine ⟨V.K,M,⟨rfl,rfl,fun x => ⟨F.patch.mem _ x,hf x⟩,fun i v => ⟨F.in_outer L _ _,hg i v⟩⟩,?_,?_⟩
  · exact homotopic_arms Q (A.face_cont φ) (d.comp (Sum.inclusion V.U)) f.j
      (fun x => (pin.1 x).trans (hf x).symm)
  · intro i
    obtain ⟨u,hu⟩ := pin.2 i
    exact ⟨A.e i center,disk_null_arms (Q' i) ((B i).face_cont plain)
      (d.comp (Sum.inclusion (U i).U)) (A.e i) u hu⟩


end SurfaceConcordance.Sum.Glue.Six.History
