import EmbeddedSurfaces.Geometry.SeedParityPresentation

/-! Detect trivial characters of the physical surface group on page loops
and, when there are two seams, on the one based bridging circuit. -/
noncomputable section
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open ProductMarking PageBoundary RimIncidence Amalgam
variable {B : Type*} [Group B]

theorem even_null (r : ℕ) (hr : 0<r)
    (α : Loops (surface (2*r)) (Horizontal.upper _ (south _)) →* B)
    (u : ∀ z, α (onLoops (Horizontal.upper _) (south _) z)=1)
    (v : ∀ z, α (mapBasedLoops (Horizontal.lower _) (.mk (Horizontal.lambda _)) z)=1) :
    α=1 := by
  let q := Horizontal.upper (2*r) (south _)
  let e := evenPhysical r hr (.refl q)
  let f := α.comp e.symm.toMonoidHom
  have h : f=1 := by
    apply Monoid.PushoutI.hom_ext_nonempty
    rintro (_ | _)
    · apply MonoidHom.ext
      intro z
      have h := even_physical_upper r hr (.refl q) z
      rw [Based.based_refl] at h
      change α (e.symm _) = 1
      exact (congrArg α (e.symm_apply_eq.mpr h.symm)).trans (u z)
    · apply MonoidHom.ext
      intro z
      have h := even_physical_lower r hr (.refl q) z
      rw [Path.Homotopic.Quotient.refl_trans] at h
      change α (e.symm _) = 1
      exact (congrArg α (e.symm_apply_eq.mpr h.symm)).trans (v z)
  apply MonoidHom.ext
  intro z
  exact (congrArg α (e.symm_apply_apply z)).symm.trans (DFunLike.congr_fun h (e z))

theorem odd_null (r : ℕ)
    (α : Loops (surface (2*r+1)) (Horizontal.upper _ (south _)) →* B)
    (u : ∀ z, α (onLoops (Horizontal.upper _) (south _) z)=1)
    (v : ∀ z, α (mapBasedLoops (Horizontal.lower _) (.mk (Horizontal.lambda _)) z)=1)
    (t : α (oddBridge r (.refl _))=1) : α=1 := by
  let q := Horizontal.upper (2*r+1) (south _)
  let e := oddPhysical r (.refl q)
  let f := α.comp e.symm.toMonoidHom
  have h : f=1 := by
    apply OddDouble.pages_ext
    · intro z
      have h := odd_physical_upper r (.refl q) z
      rw [Based.based_refl] at h
      exact (congrArg α (e.symm_apply_eq.mpr h.symm)).trans (u z)
    · intro z
      have h := odd_physical_lower r (.refl q) z
      rw [Path.Homotopic.Quotient.refl_trans] at h
      exact (congrArg α (e.symm_apply_eq.mpr h.symm)).trans (v z)
    · exact (congrArg α (e.symm_apply_eq.mpr (odd_physical_letter r (.refl q)).symm)).trans t
  apply MonoidHom.ext
  intro z
  exact (congrArg α (e.symm_apply_apply z)).symm.trans (DFunLike.congr_fun h (e z))

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_null
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_null
