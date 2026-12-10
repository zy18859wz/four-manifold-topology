import SectionCentralizer
import EmbeddedSurfaces.Geometry.RimMeridianClass

/-! Upgrade the conjugacy of outgoing meridians to a based equality at
the actual replacement. A single clean mixed-power test suffices. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open NormalUpdate RimIncidence Amalgam RoofStep Cutoff
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)
    (q : S.carrier) (θ : Circle) (a : Path q (entry (B.block A) A.cutoff θ)) (hq : q∈access (B.block A) A.cutoff)
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "M" => normalMark c s B.tube A.framed (B.aligned A) θ a hq
local notation "mu" => right (oldEdge c s) (RimSurgery.knotEdge (meridian (s).normalCircle 1)) (meridian (s).normalCircle 1,1)
local notation "nextPush" => (M).toMonoidHom.comp ((B.next A).push q)

theorem Embedded.next_meridian_of_clean (n : B.NormalizedAt q) (faith : Injective (B.push q))
    (C : SurgerySpan.CutAt (Loops S.carrier q)) (d : Loops S.carrier q)
    (clean : PowerTransport.Clean mu (nextPush d)) :
    M (Boundary.meridian (B.next A).tube.boundary q)=mu := by
  let v := M (Boundary.meridian (B.next A).tube.boundary q)
  have hc : IsConj mu v := (MeridianClass.successor c s B.tube A.framed (B.aligned A) θ a hq).symm
  obtain ⟨χ,sign,_⟩ := B.normalized_next A q n
  let χ' := χ.toMonoidHom.comp (Group.Abelianization.of.comp (M).symm.toMonoidHom)
  have posV : χ' v=.ofAdd 1 := by
    change χ (Group.Abelianization.of ((M).symm ((M) _)))=_
    rw [MulEquiv.symm_apply_apply]
    exact sign
  apply PowerTransport.signed_fiber nextPush d clean
  · exact PowerTransport.cut_nonabelian C _ ((M).injective.comp (B.faithful_history q [A] faith))
  · intro x
    exact ((MeridianClass.commutes (B.next A).tube.boundary q x).symm.map (M).toMonoidHom)
  · exact (isConj_iff_eq.mp (χ'.map_isConj hc)).trans posV
  · exact hc
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.next_meridian_of_clean
