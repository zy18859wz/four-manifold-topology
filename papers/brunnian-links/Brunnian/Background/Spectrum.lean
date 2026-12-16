module

public import Brunnian.Cyclic.Lower
public import Brunnian.Branched.Match
public import Brunnian.Background.Products
public import Brunnian.Partner.Circles
public import Brunnian.Partner.Smoothing

/-!
# The extra geometric inputs for the cyclic surgery calculation
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CoverGroups Branched

theorem spectrumInputs_of_classical (P : TheoremAInputs)
    (h₂ : SimplyConnectedSpace ↥(sphere 2)) (b : Branched.BoundaryGerm) :
    SpectrumInputs := by
  let R := P.recognition
  let G := R.basis.gluing
  let E := P.essential.lift
  let W : Branched.Models :=
    ⟨R.link,G.shapes,G.round,R.extendHandle,Branched.matchCollars G.cut standard_across b⟩
  let H : Branched.Inputs :=
    ⟨W,standard_sources h₂ R.product,R.basis.surgery,R.basis.closed,G.attach⟩
  let Q : RestrictionInputs :=
    ⟨E.covers,E.dimension,E.surgery,capExtension G.attach,E.circles,
      CompactTubeMotion.motion P.avoidance.motion R.std⟩
  exact ⟨P,H,Q⟩

theorem standard_spectrum (P : TheoremAInputs)
    (h₂ : SimplyConnectedSpace ↥(sphere 2)) (b : SupportedBoundaryGerm) : SpectrumInputs :=
  spectrumInputs_of_classical P h₂ (standard_boundary_germ b)

end Brunnian
