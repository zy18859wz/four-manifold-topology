import PrimitiveSeparator
import ChosenSmoothAnnulus
import CircleSlope
import EmbeddedSurfaces.Geometry.MarkedVerticalBlock

/-! Smooth oriented local replacement charts, with signed end access,
constructed in the physical vertical strips of the polynomial surface. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths Seed Seed.SmoothLevel

/-- Each marked physical strip contains an oriented smooth annulus with the
prescribed angular turn, sides, and paths to the two fixed ends. The global
marked product homeomorphism needs no smoothness hypothesis. -/
theorem realization {g : ℕ} (hg : 0<g) (i : CircuitIndex.Color g)
    (θ : Circle ≃ₜ BoundaryCircles.Clock) (d : ℝ) (hd : 0<d) :
    Nonempty (Realization (stripMap hg i θ) d) := by
  obtain ⟨D,marked⟩ := marked_separates g hg
  obtain ⟨thin,openZ,x,blocks⟩ := marked i θ
  obtain ⟨B,C,full,openC,physical,middle,img,enter,leave⟩ := realize hg i θ D thin openZ x blocks d hd
  let k := circleAt C
  have embk : IsEmbedding k := openC.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))
  have noEnds (v : unitInterval) (hv : v=0 ∨ v=1) (z : Circle) : (z,v)∉range k := by
    rintro ⟨w,hw⟩
    have h := middle (w,0)
    change k w=(z,v) at hw; change ((k w).2:ℝ)∈Ioo (1/3:ℝ) (2/3) at h
    rw [hw] at h; rcases hv with rfl|rfl <;> norm_num at h
  have sep : ¬JoinedIn (range k)ᶜ north south := by change ¬JoinedIn (Bank.core C)ᶜ north south; rwa [img]
  obtain ⟨b,⟨hom⟩⟩ := CircleSlope.of_homology (angular.comp k)
    (primitive k embk (noEnds 1 (Or.inr rfl)) (noEnds 0 (Or.inl rfl)) sep)
  let α := CircleSlope.reparam b
  let T := α.prodCongr (Diffeomorph.refl 𝓘(ℝ,ℝ) ℝ ∞)
  let B' := B.trans T.symm.toPartialDiffeomorph
  let C' : C(Rim.Annulus,Cylinder) := C.comp ⟨T,T.continuous⟩
  have bands : mid d C'=Bank.openBand C d := by
    ext z; constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨T q,⟨mem_univ _,hq.2⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨T.symm q,⟨mem_univ _,hq.2⟩,congrArg C (T.apply_symm_apply q)⟩
  have atOne (u : ℝ) : C' (1,u)=C (1,u) := congrArg C (Prod.ext (CircleSlope.reparam_one b) rfl)
  refine ⟨⟨B',eq_univ_of_forall (fun q => ⟨mem_univ _,full ▸ mem_univ _⟩),C',
    fun q => physical (T q),fun q => middle (T q),hom,?_,?_⟩⟩
  · rw [bands,atOne]; exact enter
  · rw [bands,atOne]; exact leave
end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.realization
