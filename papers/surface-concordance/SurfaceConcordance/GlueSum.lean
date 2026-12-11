import SurfaceConcordance.GluePieces
import SurfaceConcordance.SumPresentation

/-! The finite star of arbitrary boundary identifications of closed exteriors.
The basepoint is any point of the retained original piece. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W]
    {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {A : Disks 4 (Fin k) Z} {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}

def plain (_ : Unit) := Homeomorph.refl Rim

abbrev ClosedSum (W : Type u) [TopologicalSpace W]
    (A : Disks 4 (Fin k) Z) (B : ∀ i, Disks 4 Unit (P i)) (φ : Fin k → Rim ≃ₜ Rim) :=
  Joined (A.face φ) (B:=fun i => (B i).remains) (fun i => (B i).face plain ()) W

variable (F : ClosedSum W A B φ) (E : Extension A) (T : ∀ i, Extension (B i))

def arms : Patch.Halves (B:=fun i => (B i).remains)
    (fun i => (B i).face plain ()) lip where
  c := fun i => ((T i).collar plain).c ()
  emb := fun i => ((T i).collar plain).emb ()
  lip := fun i => ((T i).collar plain).lip ()

variable [T2Space Z] [ConnectedSpace Z] [∀ i, T2Space (P i)] [∀ i, ConnectedSpace (P i)]
    [∀ i, PathConnectedSpace (P i)] [PathConnectedSpace Z]
    (o : A.remains) (z : Z) (p : ∀ i, P i)

/-- The additional fields expressly identify both inclusions on the entire
retained exteriors. No choice of the old subgroup enters the hypotheses. -/
def Extends {Old : Subgroup (FundamentalGroup W (F.base o))}
    (M : Decomposition W (F.base o) Z z P p Old) : Prop :=
  M.old.v.val = F.base o ∧ M.old.access.toContinuousMap =
    ContinuousMap.const I (F.base o) ∧
  (∀ x : A.remains, ∃ h : F.base x ∈ M.old.U, M.fillOld.j ⟨F.base x,h⟩ = x.val) ∧
  (∀ i (y : (B i).remains), ∃ h : F.limb i y ∈ (M.side i).U,
    (M.fillSide i).j ⟨F.limb i y,h⟩ = y.val)

include J E T in
theorem presentation_of_extensions :
    ∃ (Old : Subgroup (FundamentalGroup W (F.base o)))
      (M : Decomposition W (F.base o) Z z P p Old), Extends F o z p M := by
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
  refine ⟨V.K,M,rfl,rfl,fun x => ⟨F.patch.mem _ x,hf x⟩,?_⟩
  exact fun i v => ⟨F.in_outer L _ _,hg i v⟩

variable (JZ : ModelWithCorners ℝ (Euc 4) HZ) [ChartedSpace HZ Z]
    [SecondCountableTopology Z] [IsManifold JZ ∞ Z]
    [∀ i, ChartedSpace (Euc 4) (P i)] [∀ i, IsManifold (𝓡 4) ∞ (P i)]
    [∀ i, SecondCountableTopology (P i)]
    (hA : ∀ i, DiskSmooth JZ (A.e i))
    (hB : ∀ i, DiskSmooth (𝓡 4) ((B i).e ()))

include J JZ hA hB in
omit [∀ i, PathConnectedSpace (P i)] [PathConnectedSpace Z] in
theorem presentation :
    ∃ (Old : Subgroup (FundamentalGroup W (F.base o)))
      (M : Decomposition W (F.base o) Z z P p Old), Extends F o z p M := by
  let _ := chart_pathConnected (M:=Z) JZ
  let _ (i : Fin k) := chart_pathConnected (M:=P i) (𝓡 4)
  obtain ⟨e⟩ := External.disk_extension (by decide) JZ A hA
  let t (i) := (External.disk_extension (by decide) (𝓡 4) (B i)
    (fun _ => hB i)).some
  exact presentation_of_extensions J F e t o z p

end SurfaceConcordance.Sum.Glue
