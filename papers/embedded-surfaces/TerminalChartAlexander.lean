import TerminalDiskAlexander
import EmbeddedSurfaces.Geometry.SeedDiskTail

/-! The terminal sign is fixed by geometric charts at the straight end of
the last inserted arc. Its overlap comparison and whisker are proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskAssembly
open Rim DiskTail DiskHistory

variable {g : ℕ} (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))
    (D : ∀ i, SignedKnot arcs s i) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0 < g)

/-- From signed classical knot data and positive coordinates on the final
surface and ambient chart, construct the terminal cover and its Laurent
direct sum. No surface covers or positive-loop comparisons are input. -/
def fromLastCharts
    (hs : PositiveChart o ((s (lastIndex hg)).tailSurfaceChart (lastBlock p L arcs o v hg)))
    (hx : PositiveChart v ((s (lastIndex hg)).tailAmbientChart (lastBlock p L arcs o v hg))) :
    (P : MeridianCover (preliminary p L arcs) o v) ×
      (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] DirectSum (Fin g) (fun i => (D i).cover.AlexanderModule)) := by
  apply Classical.choice
  have h : DiskTail.Represents (preliminary p L arcs) o v (terminalMeridian p L arcs o v s hg) :=
    lastRepresents p L arcs o v s hg hs hx
  obtain ⟨y,q,m,hp,eqn⟩ := h
  exact ⟨terminalAtChart arcs s D p L o v hg q m hp (isConj_iff.mpr ⟨1,by simpa using eqn⟩)⟩

end EmbeddedSurfaces.Geometry.Seed.DiskAssembly
