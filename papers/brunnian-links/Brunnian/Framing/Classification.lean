module

public import Brunnian.Framing.Basings

/-!
# Homotopy classification on products of a sphere and a circle

The only input here is unbased uniqueness for maps to a finite graph
from these connected finite CW complexes. The checks on the images
of the two peripheral generators use the concrete coordinate projections.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup FundamentalGroupoid
open Appendix EdgeCover Bouquet Pinch
open DiskProduct (fiber fix)
open scoped unitInterval

/-- Hatcher, Algebraic Topology, Example 1B.1 and Proposition 1B.9,
with free change of basepoint. The same vertex is used to compare
the two induced homomorphisms, via arbitrary paths. -/
def RoseUniqueness : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ (x : S n × Circle) (f g : C(S n × Circle,Rose m))
    (p : mk (f x) ≅ mk (vertex m)) (q : mk (g x) ≅ mk (vertex m)),
    basedAction f p = basedAction g q → f.Homotopic g

variable {n m : ℕ}

def project (n : ℕ) (i : Fin m) : C(S n × Circle,Rose m) :=
  (Wedge.loop () i).comp ContinuousMap.snd

theorem project_base (u : S n) (i : Fin m) : project n i (u,1) = vertex m :=
  Wedge.loop_one () i

def atVertex (u : S n) (i : Fin m) : mk (project n i (u,1)) ≅ mk (vertex m) :=
  eqToIso (congrArg mk (project_base u i))

theorem projected_loop (u : S n) (i : Fin m) (p : Path (u,(1 : Circle)) (u,1)) :
    basedAction (project n i) (atVertex u i) (loopClass p) =
      loopClass ((p.map (project n i).continuous).cast (project_base u i).symm
        (project_base u i).symm) := by
  change mapOfEq (project n i) (project_base u i) (loopClass p) = _
  rw [mapOfEq_apply]
  apply End.ext
  exact (Path.Homotopic.Quotient.mk_cast _ _ _).symm

theorem projected_normal (u : S n) (i : Fin m) :
    basedAction (project n i) (atVertex u i) (normal u) = loopClass (roseLoop i) := by
  refine (projected_loop u i (revolution.map (fiber u).continuous)).trans ?_
  rfl

theorem projected_longitude (i : Fin m) :
    basedAction (project 1 i) (atVertex start i) longitude = 1 := by
  refine (projected_loop start i horizontal).trans ?_
  have e : ((horizontal.map (project 1 i).continuous).cast (project_base start i).symm
      (project_base start i).symm) = Path.refl (vertex m) := by
    apply Path.ext
    funext t
    exact Wedge.loop_one () i
  rw [e]
  rfl

theorem high_projection (cl : RoseUniqueness) (hn : 2 ≤ n) (u : S n) (i : Fin m)
    (f : C(S n × Circle,Rose m)) (p : mk (f (u,1)) ≅ mk (vertex m))
    (h : basedAction f p (normal u) = loopClass (roseLoop i)) :
    f.Homotopic (project n i) := by
  let _ : SimplyConnectedSpace (S n) :=
    SphereTopology.metric_sphere_simply_connected (by rw [finrank_euclideanSpace_fin]; omega)
  exact cl (by omega) (u,1) f (project n i) p (atVertex u i)
    (single_ext (h.trans (projected_normal u i).symm))

theorem low_projection (cl : RoseUniqueness) (i : Fin m)
    (f : C(S 1 × Circle,Rose m)) (p : mk (f (start,1)) ≅ mk (vertex m))
    (h : basedAction f p (normal start) = loopClass (roseLoop i))
    (k : basedAction f p longitude = 1) : f.Homotopic (project 1 i) :=
  cl le_rfl (start,1) f (project 1 i) p (atVertex start i)
    (torus_ext (h.trans (projected_normal start i).symm) (k.trans (projected_longitude i).symm))

end Brunnian.Framing
