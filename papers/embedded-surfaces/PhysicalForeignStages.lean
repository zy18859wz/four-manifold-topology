import DiskForeignSubgroup
import MarkedEvenState
import MarkedOddState

/-! Centralizer exclusion for the actual disk history and for a positive vertical
block, without a choice of basepoint for the centralizer marking. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.PhysicalForeignStages
open Rim Rim.Cutoff RimIncidence RecognizedTower DiskUnmarkedAbsence
variable {g : ℕ} (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i,FramedTube (ss i))
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  {F : MarkedGroup.{0}}

include ts o v in
theorem preliminary (hg : 0<g) (x : DiskWhiskers.Exterior p A arcs)
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (cent : ∀ i, ∀ w : DiskAssembly.knotGroup arcs ss i, w≠1 → ∀ s t, Commute s w → Commute t w → Commute s t) :
    All (Loops _ x) F := by
  let marks := DiskAssembly.localMark arcs ss (fun i => KnotAbelianization.centerCharacter (ts i))
    (fun i => KnotAbelianization.center_positive (ts i))
  obtain ⟨roof,_,_⟩ := BasedDiskGroup.simultaneous_exit p A arcs ss o v hg
  let surface : SurfaceIn (roundSphere 4 (by decide) v) :=
    ⟨orientedSurface g o,DiskHistory.preliminary p A arcs,DiskHistory.preliminary_embedding p A arcs⟩
  letI : PathConnectedSpace (DiskWhiskers.Exterior p A arcs) := surfaceComplement_pathConnected surface
  let b := PathConnectedSpace.somePath (DiskWhiskers.base p A arcs ss) x
  exact pull ((RoofStep.rebase b).trans roof) (finite marks nonmeta cent)

variable {X : ClosedOriented 4} {S : SurfaceIn X} (c : Coordinates S)
    {k : LongArc} (s : Cutoff k) (T : FramedTube s)
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)

include T in
theorem stage (edge : Injective L)
    (χ : OldGroup c s →* Zc) (positive : χ (oldMeridian c s)=.ofAdd 1) (null : χ (oldSlope c s)=1)
    (old : All (OldGroup c s) F) (facts : EvenReflectKnot.LocalFacts s)
    (nonmeta : ∃ a b : commutator F.carrier, ¬Commute a b)
    (sep : ¬∃ f : (Loops _ (s.normalCircle 1)) →* F.carrier,Injective f) :
    All (Amalgam.GroupPushout L R) F := by
  let b : Alexander.Marking (Loops _ (s.normalCircle 1)) := ⟨KnotAbelianization.centerCharacter T,_,KnotAbelianization.center_positive T⟩
  obtain ⟨ψ,_,right,_⟩ := SuccessorCharacter.extend_character c s χ b.character positive null b.positive
  have hz : Subgroup.center (Loops _ (s.normalCircle 1))=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    by_contra n
    apply facts.nonsolvable
    apply Group.isSolvable_of_comm
    intro a b
    exact (facts.centralizers x n a b (Subgroup.mem_center_iff.mp hx a) (Subgroup.mem_center_iff.mp hx b)).eq
  exact DiskForeignSubgroup.rim L b edge ψ right nonmeta old facts.centralizers hz sep

end EmbeddedSurfaces.Geometry.Seed.PhysicalForeignStages
#print axioms EmbeddedSurfaces.Geometry.Seed.PhysicalForeignStages.preliminary
#print axioms EmbeddedSurfaces.Geometry.Seed.PhysicalForeignStages.stage
