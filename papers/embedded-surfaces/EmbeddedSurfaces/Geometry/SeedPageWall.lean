import EmbeddedSurfaces.Geometry.SeedPageBoundary

/-! The polynomial surface is the union of two copies of the marked page
and the vertical annular locus along its unpaired perimeter. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.PageBoundary
open HeightBall ProductMarking

/-- Union in the page of the unpaired perimeter and the endpoints of all ports. -/
def perimeter (g : ℕ) : Set (Page g) :=
  {y | ∃ q : Square, Quotient.mk _ q=y ∧ ‖q.val‖=1 ∧ ∀ (i : Fin g) (b : Bool) (u : unitInterval),
    q=port i b u → u=0 ∨ u=1}

/-- The horizontal pages together with the vertical perimeter in the product. -/
def wall (g : ℕ) : Set (Page g × unitInterval) := {p | (p.2=0 ∨ p.2=1) ∨ p.1∈perimeter g}

theorem wall_iff {g : ℕ} (y : Page g × unitInterval) :
    y ∈ wall g ↔ ((actual g).symm y).val ∈ surface g := by
  rcases y with ⟨x,t⟩
  constructor
  · rintro (ht|⟨q,rfl,hq,off⟩)
    · exact endpoint g _ t ht
    · exact (surface_iff _ _ _).mpr (Or.inr ⟨hq,off⟩)
  · obtain ⟨q,rfl⟩ := Quotient.mk_surjective x
    intro h
    rcases (surface_iff _ _ _).mp h with ht|⟨hq,off⟩
    · exact Or.inl ht
    · exact Or.inr ⟨q,rfl,hq,off⟩

/-- The boundary identification is a homeomorphism to the entire wall. -/
def surfaceEquiv (g : ℕ) : surface g ≃ₜ wall g where
  toFun z := ⟨actual g ⟨z.val,z.property.le⟩, (wall_iff _).mpr (by rw [Homeomorph.symm_apply_apply]; exact z.property)⟩
  invFun p := ⟨((actual g).symm p.val).val,(wall_iff _).mp p.property⟩
  left_inv z := by
    apply Subtype.ext
    let u : body g := ⟨z.val,z.property.le⟩
    exact congrArg (fun p : body g => p.val) ((actual g).symm_apply_apply u)
  right_inv p := by apply Subtype.ext; exact (actual g).apply_symm_apply _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (actual g).continuous.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((actual g).symm.continuous.comp continuous_subtype_val)

end EmbeddedSurfaces.Geometry.Seed.PageBoundary
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.surfaceEquiv
