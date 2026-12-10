import EmbeddedSurfaces.Geometry.SeedPageOrder
import EmbeddedSurfaces.Geometry.SeedPagePerimeter
/-! The south boundary circuit crosses each full four-port block in the
order 0,3,2,1. All paths used here are on the actual vertical boundary. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.PageCircuit
open ProductMarking PageGaps PagePerimeter PageOrder
variable {g : ℕ}

def leftNode (k : ℕ) (hk : k<2*g) : Side g :=
  node g (left g k) (by
    cases k with
    | zero => exact (initial g (by omega)).finish
    | succ k => exact (gapEdge hk).finish)

def rightNode (k : ℕ) (hk : k<2*g) : Side g :=
  node g (right g k) (by
    by_cases h : k+1<2*g
    · exact (gapEdge h).start
    · exact (terminal g k (by omega)).start)

def south (g : ℕ) (h : 0<g) : Side g := node g (-3) (initial g h).start

theorem south_eq (g : ℕ) (h : 0<g) : (south g h).val=PageBoundary.south g := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change (rim (-3)).val=(0,-1)
  exact rim_south

theorem paired (k : ℕ) (h : k<2*g) : leftNode k h=rightNode (mate g k) (mate_lt h) := by
  obtain ⟨i,b,rfl⟩ := slot_onto h
  simp only [mate_slot]
  apply pair_nodes

def between (k : ℕ) (h : k+1<2*g) : Path (rightNode k (by omega)) (leftNode (k+1) h) :=
  (gapEdge h).path

def beginPath (g : ℕ) (h : 0<g) : Path (south g h) (leftNode 0 (by omega)) := (initial g h).path

def endPath (k : ℕ) (h : k+1=2*g) : Path (rightNode k (by omega)) (south g (by omega)) :=
  (terminal g k h).path.cast rfl (south_nodes _ _).symm

def nextPath (n : ℕ) (h : n+1<count g) :
    Path (leftNode (visit g n) (visit_lt (by omega)))
      (leftNode (visit g (n+1)) (visit_lt h)) := by
  have eqn := advance h
  have hk : mate g (visit g n)+1 < 2*g := eqn ▸ visit_lt h
  exact (between _ hk).cast (paired _ _) (by congr 1; exact eqn.symm)

def toVisit (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n<count g) :
    Path (south g hg) (leftNode (visit g n) (visit_lt hn)) :=
  match n with
  | 0 => (beginPath g hg).cast rfl (by simp only [first])
  | n+1 => (toVisit g hg n (by omega)).trans (nextPath n hn)

def lastPath (n : ℕ) (h : n+1=count g) :
    Path (leftNode (visit g n) (visit_lt (by omega))) (south g (by have := last h; omega)) :=
  (endPath _ (last h)).cast (paired _ _) rfl

/-- A closed boundary path through the south midpoint for both parities. -/
def loop (g : ℕ) (hg : 0<g) : Path (south g hg) (south g hg) :=
  (toVisit g hg (count g-1) (by have := count_pos hg; omega)).trans
    (lastPath _ (by have := count_pos hg; omega))

def circle (g : ℕ) (hg : 0<g) : C(AddCircle (1:ℝ),Side g) :=
  circleOf (loop g hg).toContinuousMap ((loop g hg).source.trans (loop g hg).target.symm)

/-- The circuit and its vertical translates in the original smooth surface
(the circuit is given with a continuous parametrization). -/
def cylinder (g : ℕ) (hg : 0<g) : C(AddCircle (1:ℝ) × unitInterval,surface g) :=
  vertical.comp ((circle g hg).prodMap (.id _))

theorem through_south (g : ℕ) (hg : 0<g) : ((circle g hg) 0).val=PageBoundary.south g := by
  have h := circleOf_at (loop g hg).toContinuousMap ((loop g hg).source.trans (loop g hg).target.symm) 0
    (by norm_num)
  change (circle g hg) (0:AddCircle (1:ℝ)) = (loop g hg) 0 at h
  exact (congrArg Subtype.val (h.trans (loop g hg).source)).trans (south_eq g hg)

end EmbeddedSurfaces.Geometry.Seed.PageCircuit
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCircuit.cylinder
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCircuit.through_south
