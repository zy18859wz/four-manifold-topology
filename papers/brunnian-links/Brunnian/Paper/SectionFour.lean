module

public import Brunnian.Library.Satellites
public import Brunnian.Paper.Restriction
public import Brunnian.CoveringLink.Charts
public import Brunnian.CoveringLink.Pieces
public import Brunnian.Cyclic.Markings
public import Brunnian.Cyclic.Saturation

/-!
# The covering links, the exact invariant and Theorem B

For Proposition 4.1 one may give a closed covering sphere in arbitrary
coordinates and any compatible branch chart. Only the cyclicity of the
companion group is required for the topological assertion. The smooth
conclusions carry the extra exoticity condition locally.

Theorem 4.4 gives the exact signed divisors in all three manifolds and
also for a literal copy of the interior. Theorem B compares different
companions as well as different choices for one fixed companion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Function Set Library KnotUnits CoverGroups

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (r : Rigidity)
    {M N : Four} {K : Tubed M} {J : Tubed N}
    {m : ℕ} {p q : Fin m → ℕ} {U D V' C : LinkData (Fin m)}

include g s d l t r

theorem proposition_4_1 {e : ℕ} [NeZero e] {i : Fin m} {u v z : V → V}
    (S : Presented K (axisWord p) U D)
    (round : M.pts = sphere 4) (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (h : Nonempty (K.ext.π ≃* Zed)) (he : u '' belt = D.L i)
    (b : BranchedSource N u v z e) :
    ∃ (f : V → V) (L : LinkData (SheetLabel i e)), IsDiff f N.pts (sphere 4) ∧
      (∀ k : {k // k ≠ i}, f '' (N.pts ∩ z ⁻¹' D.L k.val) = ⋃ j, L.L (j,k)) ∧
      CoveringLinkConclusion K p i e L := by
  let P := g.spectrum s d l t r
  exact proposition_4_1_presented P.links P.branch t.tubes S round hm hp h he b

/-- Recovery via the smooth unlink test allows all branch charts on a
component. The auxiliary value 1 records the empty degree set. -/
theorem recovery_by_branching (S : Presented K (axisWord p) U D)
    (hm : 2 ≤ m) (hp : ∀ k, 0 < p k) (h : Hypothesis11 K) (i : Fin m) :
    IsGreatest (insert 1 (smoothUnlinkDegrees D.L i)) (p i) := by
  let P := g.spectrum s d l t r
  obtain ⟨_,_,T,_,e,_⟩ := S.adapt P.links.satellite.axis h.1
  rw [← e]
  exact T.intrinsic_recovery P.links P.branch t.tubes hm hp h i

theorem theorem_4_4 (S : Presented K (axisWord p) U D)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (h : Hypothesis11 K) : Spectra D p :=
  theorem_4_4_presented (g.spectrum s d l t r) S hm hp h

theorem theorem_4_4_singular (H : FirstHurewicz) (S : Presented K (axisWord p) U D)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (h : Hypothesis11 K) : Integral.LinkFormula H D p :=
  Integral.link_formula H (theorem_4_4 g s d l t r S hm hp h)

theorem theorem_B_distinct (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : Hypothesis11 K) (h' : Hypothesis11 J)
    (S : Presented K (axisWord p) U D) (T : Presented J (axisWord q) V' C)
    (hne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) : Different D C :=
  theorem_B_presented (g.spectrum s d l t r) hm hp hq h h' S T hne

theorem theorem_B (h : Hypothesis11 K) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (U : LinkData (Fin m)) (b : FreeGroup (Fin m) ≃* U.X.π)
      (D : ℕ → LinkData (Fin m)),
      (∀ n, ∃ S : Satellite K (axisWord (axisFamily m n)) U (D n), S.b = b ∧ S.Positive) ∧
      SphereFamily D (fun _ => U) :=
  Brunnian.theorem_B (g.spectrum s d l t r) (Disks.standard_signs g.disks) h m hm

theorem infinite_links_exist (existsK : CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (D : ℕ → LinkData (Fin m)) (U : LinkData (Fin m)), SphereFamily D (fun _ => U) :=
  Brunnian.infinite_links_exist (g.spectrum s d l t r) (Disks.standard_signs g.disks)
    existsK m hm

end Brunnian.Paper
