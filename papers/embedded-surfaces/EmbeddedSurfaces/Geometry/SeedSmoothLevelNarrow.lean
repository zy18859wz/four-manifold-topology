import EmbeddedSurfaces.Geometry.SeedSmoothLevelAnnulus

/-! Shrink an individual smooth component annulus into an arbitrary open
neighborhood of its core, preserving its angular parameter and signed sides. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel

private def radial (r : ℝ) (hr : 0<r) :
    PartialDiffeomorph Rim.annulusModel Rim.annulusModel Rim.Annulus Rim.Annulus ∞ := by
  let b := (OpenPartialHomeomorph.refl Circle).prod (OpenPartialHomeomorph.univBall (0:ℝ) r)
  exact {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := (contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)).contMDiffOn
    contMDiffOn_invFun := by
      intro q hq
      have ht : q.2∈Metric.ball 0 r := OpenPartialHomeomorph.univBall_target (0:ℝ) hr ▸ hq.2
      have s : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0:ℝ) r).symm q.2 :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
      exact (contMDiffAt_fst.prodMk (s.contMDiffAt.comp q contMDiffAt_snd)).contMDiffWithinAt }

theorem narrow {g : ℕ} (A : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞)
    (full : A.target=univ) (U : Set (surface g)) (oU : IsOpen U) (core : ∀z : Circle, A.symm (z,0)∈U) :
    ∃ (r : ℝ) (B : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞),
      0<r ∧ B.target=univ ∧ B.source⊆U ∧ B.source⊆A.source ∧
      ∀z t, B.symm (z,t)=A.symm (z,OpenPartialHomeomorph.univBall (0:ℝ) r t) := by
  have cs : Continuous A.symm := (contMDiffOn_univ.mp (full ▸ A.contMDiffOn_invFun)).continuous
  have all0 : (univ : Set Circle) ×ˢ ({0}:Set ℝ) ⊆ A.symm ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    obtain rfl : t=0 := ht
    exact core z
  obtain ⟨N,V,_,hV,hN,h0,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=Circle)) (isCompact_singleton (x:=(0:ℝ))) (oU.preimage cs) all0
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton _))
  let R := radial r hr
  let B := A.trans R.symm
  refine ⟨r,B,hr,eq_univ_of_forall (fun q => ⟨⟨mem_univ _,by simp⟩,full ▸ mem_univ _⟩),?_,fun _ h => h.1,fun _ _ => rfl⟩
  intro x hx
  have ht : (A x).2∈(OpenPartialHomeomorph.univBall (0:ℝ) r).target := hx.2.2
  rw [OpenPartialHomeomorph.univBall_target (0:ℝ) hr] at ht
  exact A.left_inv hx.1 ▸ (show A.symm (A x)∈U from sub ⟨hN (mem_univ _),ball ht⟩)

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.narrow
