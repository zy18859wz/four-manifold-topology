import IntrinsicCutSite
import PhysicalCutRebase
import PhysicalFirstClass
import PhysicalHistoryClasses

/-! Finite physical rigidity from data on the parameter surface and on
individual knots. The input list does not mention any successive exterior,
outgoing tube, surgery homomorphism, or recognition conclusion. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History
open SurgerySpan RecognizedTower NormalUpdate Labels RimIncidence Cutoff RoofStep Amalgam
variable {S : ClosedOriented 2} {I : Type} (labels : I → MarkedGroup.{0})
    (knots : ∀ i, KnotDatum (labels i)) (q : S.carrier)

/-- Data in the surface and the individual knot complement. The basepoint
misses the closed band. The two peripheral basis equations belong to the
actual cut vertex group in the parameter surface. -/
structure MarkedSite where
  site : Site S
  marking : IntrinsicCut site
  outside : q∈(AnnularCut.removed site.cylinder site.cutoff.d)ᶜ
  label : I
  sign : ℤˣ
  leaf : Loops _ (site.cutoff.normalCircle 1) ≃* (labels label).carrier
  positive : leaf (meridian site.cutoff.normalCircle 1)=(labels label).mark.meridian
  longitude : (leaf (Seed.BasedDiskGroup.toCenter site.cutoff (site.framed.constantLongitude 1)))⁻¹=
    (knots label).longitude^(sign:ℤ)

namespace MarkedSite
variable {labels knots q} (M : MarkedSite labels knots q)
private def route : Path q M.site.nativeBank :=
  let U := (AnnularCut.removed M.site.cylinder M.site.cutoff.d)ᶜ
  let cn := AnnularCut.thick_connected M.site.cylinder M.site.cylinder_open M.site.cutoff.d M.site.cutoff.hd.le M.marking.connected
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp cn
  (PathConnectedSpace.somePath (⟨q,M.outside⟩ : U) (M.site.nativeCover M.marking.connected).center).map continuous_subtype_val

private theorem route_access {X : ClosedOriented 4} (B : Embedded S X) (t : unitInterval) :
    M.route t ∈access (B.block M.site) M.site.cutoff := by
  intro inside
  by_contra! below
  let U := (AnnularCut.removed M.site.cylinder M.site.cutoff.d)ᶜ
  let cn := AnnularCut.thick_connected M.site.cylinder M.site.cylinder_open M.site.cutoff.d M.site.cutoff.hd.le M.marking.connected
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp cn
  let p := PathConnectedSpace.somePath (⟨q,M.outside⟩ : U) (M.site.nativeCover M.marking.connected).center
  have ht : |(M.site.annulus (p t).val).2| < M.site.cutoff.d := below
  exact (p t).property ⟨M.site.annulus (p t).val,⟨mem_univ _,(abs_lt.mp ht).1.le,(abs_lt.mp ht).2.le⟩,
    M.site.annulus.left_inv inside⟩

def native := M.marking.entry M.label M.sign
def entry := CutSite.rebaseEntry (rebase M.route) M.native

theorem local_cut {X : ClosedOriented 4} (B : Embedded S X) :
    Nonempty (CutSite labels knots q B M.site M.entry) := by
  obtain ⟨C⟩ := M.marking.realize labels knots B M.label M.sign M.leaf M.positive M.longitude
  exact ⟨C.prepend M.route (M.route_access B)⟩

/-- Consecutive intrinsic markings match up to a surface access path and
signed conjugacy of the previous stable letter. -/
def Linked (N : MarkedSite labels knots q) : Prop :=
  ∃ p : Path M.site.nativeBank N.site.nativeBank,
    Follows M.native.cut (CutSite.rebaseEntry (rebase p) N.native).cut

theorem link_to_common {N : MarkedSite labels knots q} (linked : M.Linked N) : Follows M.entry.cut N.entry.cut := by
  obtain ⟨p,hp⟩ := linked
  exact CutSite.follows M.route N.route p M.native N.native hp

variable {X : ClosedOriented 4} (L : List (MarkedSite labels knots q))

theorem cuts (B : Embedded S X) : CutsAlong labels knots q B (L.map site) (L.map entry) := by
  induction L generalizing B with
  | nil => exact True.intro
  | cons M L ih => exact ⟨M.local_cut B,ih (B.next M.site)⟩

theorem entry_labels : (L.map entry).map Entry.label=L.map label := by
  induction L with
  | nil => rfl
  | cons M L ih => exact congrArg (M.label :: ·) ih

theorem follows (h : L.IsChain Linked) : (L.map entry).IsChain (fun a b => Follows a.cut b.cut) :=
  List.isChain_map_of_isChain entry (fun a _ linked => a.link_to_common linked) h

end MarkedSite

variable {X : ClosedOriented 4} (B : Embedded S X) (n : B.NormalizedAt q)
    (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (L : List (MarkedSite labels knots q)) (d₀ : Loops S.carrier q)
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d₀))
    (reflection : CurveRecovery.reflectsCyclicConjugates (B.push q) d₀)
    (matchFirst : ∀ e∈(L.map MarkedSite.entry).head?,IsConj d₀ e.cut.curve ∨ IsConj d₀⁻¹ e.cut.curve)
    (linked : L.IsChain MarkedSite.Linked) (unique : (L.map MarkedSite.label).Nodup)
    (sep : DistinctLabels labels) (absent : ∀ i,Absent (B.state q n).toMarkedGroup (labels i))

include clean reflection matchFirst in
private theorem initial : ∀ e∈(L.map MarkedSite.entry).head?,Ready labels (B.state_normalized q n faith tf) e := by
  intro e he
  let initial := B.initial_of_signed_class q n faith tf e.cut d₀ clean reflection (matchFirst e he)
  exact initial.ready labels knots e rfl

include faith tf clean reflection matchFirst linked unique sep absent in
theorem Embedded.intrinsic_recovery :
    let Y:=B.perform (L.map MarkedSite.site)
    ∀ (f : Loops S.carrier q ≃* Loops S.carrier q) (g : Exterior Y q ≃* Exterior Y q),
      g (Boundary.meridian Y.tube.boundary q)=Boundary.meridian Y.tube.boundary q →
      (∀ p,g (Y.push q p)=Y.push q (f p)) → ∀ M∈L, ∃ u : Loops S.carrier q,
        f M.entry.cut.curve=MulAut.conj u M.entry.cut.curve ∨ f M.entry.cut.curve=MulAut.conj u M.entry.cut.curve⁻¹ := by
  intro Y f g meridian compatible M hM
  apply B.physical_recovery labels knots q n faith tf (L.map MarkedSite.site) (L.map MarkedSite.entry)
    (MarkedSite.cuts L B) (initial labels knots q B n faith tf L d₀ clean reflection matchFirst)
    (MarkedSite.follows L linked) ((MarkedSite.entry_labels L).symm ▸ unique) sep absent f g meridian compatible M.entry (List.mem_map_of_mem hM)

include faith tf clean reflection matchFirst linked unique sep absent in
theorem Embedded.intrinsic_extendable (D : List (BasedCurve S q)) (simple : SimpleIsotopy S)
    (nonsep : ∀ c∈D,Nonseparating S c.cls)
    (matchLabels : ∀ c∈D,∃ M∈L,IsConj c.element M.entry.cut.curve ∨ IsConj c.element⁻¹ M.entry.cut.curve) :
    let Y:=B.perform (L.map MarkedSite.site)
    (∃ k≠1,PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
    let H:=stabilizer S (D.map fun c=>c.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  apply B.extendable_of_local_cuts labels knots q n faith tf (L.map MarkedSite.site) (L.map MarkedSite.entry)
    (MarkedSite.cuts L B) (initial labels knots q B n faith tf L d₀ clean reflection matchFirst) (MarkedSite.follows L linked)
    ((MarkedSite.entry_labels L).symm ▸ unique) sep absent D simple nonsep
  intro c hc
  obtain ⟨M,hM,signed⟩ := matchLabels c hc
  exact ⟨_,List.mem_map_of_mem hM,signed⟩
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.intrinsic_recovery
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.intrinsic_extendable
