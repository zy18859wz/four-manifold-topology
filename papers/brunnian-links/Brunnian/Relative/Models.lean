module

public import Brunnian.Relative.Slices
public import Brunnian.Links.Models

/-!
# Relative disk-link models

All disk links live in the ordinary round four-ball. Both charts used in
capping are fixed for the whole family. A tube is a product of closed
two-disks meeting the ambient boundary in the side over the boundary
of its core disk. The literal drilled set has corners. We record a smooth
rounding separately.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function

variable {ι : Type}

/-- Parallel disks in an identified four-ball. Both copies of the ball
use this same identification on their boundaries. -/
structure StandardChart (Δ : ι → Region) where
  t : ι → ℝ
  inj : Injective t
  small : ∀ i, |t i| < 1
  chart : V → V
  diff : IsDiff chart (disk 4) plus
  subset : ∀ i, Δ i ⊆ disk 4
  image : ∀ i, chart '' Δ i = front (t i)

def StandardDisks (Δ : ι → Region) : Prop := Nonempty (StandardChart Δ)

/-- A neat disk in the positive hemisphere. Near its boundary the height
coordinate is a positive constant times the source height. This explicit
collar condition certifies transversality. -/
structure FaceChart (D : Region) where
  map : V → V
  emb : IsEmb map curved plus
  image : map '' curved = D
  proper : ∀ x ∈ curved, map x ∈ equator ↔ x 2 = 0
  height : ∃ c : ℝ, 0 < c ∧ ∃ U : Region, IsOpen U ∧ curved ∩ flat ⊆ U ∧
    ∀ x ∈ curved ∩ U, map x 2 = c * x 2

structure PositiveDisks (L : ι → Region) : Prop where
  chart : ∀ i, Nonempty (FaceChart (L i))
  disjoint : Pairwise (fun i j => Disjoint (L i) (L j))

def displayed (g : V → V) (L : ι → Region) : ι → Region := fun i => g '' L i

/-- An embedded disk system, including actual boundary and neatness. -/
structure DiskLink (L : ι → Region) : Prop where
  subset : ∀ i, L i ⊆ disk 4
  disks : ∀ i, Diffeomorphic (disk 2) (L i)
  disjoint : Pairwise (fun i j => Disjoint (L i) (L j))
  boundary : ∀ i, edge 2 (L i) = L i ∩ sphere 3
  neat : ∃ g, IsDiff g (disk 4) plus ∧ PositiveDisks (displayed g L)

def block : Region := {x ∈ plane 4 | squareSum 0 2 x ≤ 1 ∧ squareSum 2 4 x ≤ 1}
def core : Region := {x ∈ block | x 0 = 0 ∧ x 1 = 0}
def normalOpen : Region := {x ∈ block | squareSum 0 2 x < 1}
def corner : Region := {x ∈ block | squareSum 0 2 x = 1 ∧ squareSum 2 4 x = 1}

structure DiskTubes (L : ι → Region) (u : ι → V → V) : Prop where
  emb : ∀ i, IsEmb (u i) block plus
  disjoint : Pairwise (fun i j => Disjoint (u i '' block) (u j '' block))
  proper : ∀ i x, x ∈ block → (u i x ∈ equator ↔ squareSum 2 4 x = 1)
  center : ∀ i, u i '' core = L i

def raw (u : ι → V → V) : Region := plus \ ⋃ i, u i '' normalOpen
def corners (u : ι → V → V) : Region := ⋃ i, u i '' corner

/-- The rounded manifold lies in the literal exterior and agrees with it
up to a homeomorphism smooth in both directions away from the corner set.
A diffeomorphism on the open interiors is also specified. -/
structure Rounding (C E : Region) (Z : Four) : Prop where
  compact : Z.Compact
  subset : Z.pts ⊆ C
  round : ∃ g, TopIso g C Z.pts ∧ IsDiff g (int4 C) (int4 Z.pts) ∧
    IsDiff g (C \ E) (Z.pts \ g '' E)

/-- A compact disk exterior, in hemisphere coordinates. -/
def DiskExterior (L : ι → Region) (Z : Four) : Prop :=
  (∀ i, L i ⊆ disk 4) ∧ ∃ g u, IsDiff g (disk 4) plus ∧
    DiskTubes (displayed g L) u ∧ Rounding (raw u) (corners u) Z

/-- The open complement in the interior of the four-ball. -/
def openDisks (L : ι → Region) := int4 (disk 4) \ ⋃ i, L i

/-- Capping by a fixed second copy of the given standard disk system.
The maps on the equatorial boundary are required to agree pointwise. -/
structure DoubleChart where
  north : V → V
  south : V → V
  northDiff : IsDiff north (disk 4) plus
  southDiff : IsDiff south (disk 4) minus
  same : EqOn north south (sphere 3)

def DoubleChart.capWith (c : DoubleChart) (Δ L : ι → Region) (i : ι) : Region :=
  c.north '' L i ∪ c.south '' Δ i

/-- The conclusions for one member of the family in Corollary 4.5. -/
structure DiskConclusion (Δ L : ι → Region) (Z : Four) : Prop where
  link : DiskLink L
  boundary : ∀ i, L i ∩ sphere 3 = Δ i ∩ sphere 3
  topological : Isotopic false (disk 4) (sphere 3) L Δ
  exotic : ¬ PairDiff (disk 4) L Δ
  proper : ∀ S : Set ι, S ≠ univ →
    Isotopic true (disk 4) (sphere 3) (fun i : S => L i) (fun i : S => Δ i)
  exterior : DiskExterior L Z
  compact : Z.Compact
  interior : Diffeomorphic (int4 Z.pts) (openDisks L)

end Brunnian.Relative

