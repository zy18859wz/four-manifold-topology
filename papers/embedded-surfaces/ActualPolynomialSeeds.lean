import ActualFramedHistory
import ActualEvenSeedNormalized
import ActualOddSeedNormalized

/-! Retain the parameter surface of the seed so that subsequent operations
can use the explicit geometric curve system on that same parameter. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.PolynomialSeed
open Rim RimIncidence Rim.History KnotAbelianization FramedSeedGroups

def OnModel (g : ℕ) (hg : 0<g) : Prop :=
  ∃ (B : Embedded (closedSurface g hg) (roundSphere 4 (by decide) fourSphereOrientation))
    (q : surface g), Injective (B.push q) ∧ B.NormalizedAt q

private theorem pack {M₀ : ClosedOriented 2} {X : ClosedOriented 4} (F : SurfaceIn X) (same : F.surface=M₀)
    (D : ProductTube F.parametrization) (q : F.surface.carrier)
    (fw : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (bw : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
    (faith : Injective (onLoops (D.unitSection (.const _ 1)) q))
    (e : Group.Abelianization (Loops _ ((D.unitSection (.const _ 1)) q)) ≃* Zc)
    (ep : e (Group.Abelianization.of (Boundary.meridian D.boundary q))=.ofAdd 1)
    (null : ∀ a, Group.Abelianization.of (onLoops (D.unitSection (.const _ 1)) q a)=1) :
    ∃ (B : Embedded M₀ X) (p : M₀.carrier), Injective (B.push p) ∧ B.NormalizedAt p := by
  subst M₀
  exact ⟨⟨F.parametrization,F.embedded,D,fw,bw⟩,q,faith,e,ep,null⟩

section Framed
variable (k : LongArc) (s : Cutoff k) (T : FramedTube s) (infinite : orderOf (longitude T)=0)

include infinite
theorem even (r : ℕ) (hr : 0<r) : OnModel (2*r) (by omega) := by
  obtain ⟨F,eqn,_,D,q,fw,bw,faith,n⟩ := ActualEvenSeedNormalized.construct_on_model r hr pole chart
    (fun _ => k) (fun _ => s) (fun _ => T) (fun _ => endCharacter T) (fun _ => end_positive T)
    (fun _ => infinite) k s (preferred T) (centerCharacter T) (center_positive T)
    (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans infinite)
  obtain ⟨e,ep,null,_,_⟩ := n.signed_abelianization
    ⟨fun _ => (endEquiv T).isCyclic.mpr inferInstance,(centerEquiv T).isCyclic.mpr inferInstance⟩
  exact pack F eqn D q fw bw faith e ep null

theorem odd (r : ℕ) : OnModel (2*r+1) (by omega) := by
  obtain ⟨F,eqn,_,D,q,fw,bw,faith,n⟩ := ActualOddSeedNormalized.construct_on_model r pole chart
    (fun _ => k) (fun _ => s) (fun _ => T) (fun _ => endCharacter T) (fun _ => end_positive T)
    (fun _ => infinite) k s (preferred T) k s (preferred T)
    (centerCharacter T) (centerCharacter T) (center_positive T) (center_positive T)
    (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans infinite)
    (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans infinite)
  obtain ⟨e,ep,null,_,_⟩ := n.signed_abelianization
    ⟨fun _ => (endEquiv T).isCyclic.mpr inferInstance,(centerEquiv T).isCyclic.mpr inferInstance,
      (centerEquiv T).isCyclic.mpr inferInstance⟩
  exact pack F eqn D q fw bw faith e ep null

end Framed

private theorem along {a b : ℕ} {ha : 0<a} {hb : 0<b} (e : a=b) (h : OnModel a ha) : OnModel b hb := by
  cases e
  exact h

theorem all_genera {J : ClassicalKnot} (P : FramedPresentation J) (inc : OrientedCap.IncompressiblePeriphery J)
    (g : ℕ) (hg : 0<g) : OnModel g hg := by
  let inf := P.infinite inc (preferred P.tube)
  by_cases h : g%2=0
  · have e : 2*(g/2)=g := by omega
    exact along e (even P.arc P.cutoff P.tube inf (g/2) (by omega))
  · have e : 2*(g/2)+1=g := by omega
    exact along e (odd P.arc P.cutoff P.tube inf (g/2))

end EmbeddedSurfaces.Geometry.Seed.PolynomialSeed
#print axioms EmbeddedSurfaces.Geometry.Seed.PolynomialSeed.all_genera
