import SurfaceConcordance.CohomBasic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.PathConnected

/-! Trivialize the fibers by paths from v. Transport in these coordinates
is the given representation applied to the whiskered loop. -/
noncomputable section
namespace SurfaceConcordance.LocalOne
open Path.Homotopic
open scoped Classical
variable {S : Type*} [TopologicalSpace S] {v x y z : S}

def marking [PathConnectedSpace S] (v : S) (x : S) : Path v x :=
  if h : x = v then (Path.refl v).cast rfl h else PathConnectedSpace.somePath v x

theorem marking_base [PathConnectedSpace S] (v : S) : marking v v = Path.refl v := by
  simp [marking]

variable (b : ∀ x : S, Path v x)

def based (p : Path x y) : Path v v := ((b x).trans p).trans (b y).symm

def hol (p : Path x y) : FundamentalGroup S v := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (based b p))

theorem hol_congr {p q : Path x y} (h : p.Homotopic q) : hol b p = hol b q :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (((Path.Homotopic.refl _).hcomp h).hcomp
    (Path.Homotopic.refl _)))

theorem hol_refl (x : S) : hol b (Path.refl x) = 1 := by
  apply congrArg FundamentalGroup.fromPath
  change Path.Homotopic.Quotient.mk (based b (Path.refl x)) = Path.Homotopic.Quotient.refl v
  simp only [based,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

theorem hol_trans (p : Path x y) (q : Path y z) :
    hol b (p.trans q) = hol b q * hol b p := by
  change _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (based b p)).trans
    (Path.Homotopic.Quotient.mk (based b q)))
  apply congrArg FundamentalGroup.fromPath
  simp only [based,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (b y)).symm (Path.Homotopic.Quotient.mk (b y)),
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem undo (p : Path x y) :
    ((based b p).trans (b y)).Homotopic ((b x).trans p) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [based,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]

variable (hb : b v = Path.refl v)
include hb

theorem hol_mark (x : S) : hol b (b x) = 1 := by
  apply congrArg FundamentalGroup.fromPath
  change Path.Homotopic.Quotient.mk (based b (b x)) = Path.Homotopic.Quotient.refl v
  simp only [based,hb,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_symm]

theorem hol_loop (p : Path v v) : hol b p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  apply congrArg FundamentalGroup.fromPath
  simp only [based,hb,Path.refl_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]

end SurfaceConcordance.LocalOne
