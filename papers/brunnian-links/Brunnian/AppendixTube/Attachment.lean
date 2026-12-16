module

public import Brunnian.AppendixTube.Junction
public import Brunnian.Framing.Regular
public import Brunnian.Level.Main

/-!
# Exact radial attachments after smooth approximation

The smoothed level construction uses negative real rays. The
approximation agrees with the original complex coordinates near each
zero. After taking the connected components with boundary and reducing
the tube radii, their intersections with the closed tubes are exactly
the stated radial cylinders.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix Bouquet EdgeCover Framing

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

theorem attachment (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (ht : T.Smooth) (g : C(T.X,Rose m))
    (h : ∀ i, (g.comp (T.face i)).Homotopic ((Wedge.loop () i).comp ContinuousMap.snd)) :
    ∃ V : Fin m → Seifert n, (Pairwise fun i j => Disjoint (V i).carrier (V j).carrier) ∧
      (∀ i, (V i).boundary = L.component i) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
        (V i).carrier ∩ T.smallTube i r = T.initialRay i r ∧
        ∀ j, j ≠ i → Disjoint (V j).carrier (T.smallTube i r) := by
  obtain ⟨F,z,s,f⟩ := T.functions g h
  obtain ⟨V,d,b,a⟩ := Level.boundary_exact (Level.relative_of_sard sard) level hn F
    (fun i x hx => regular_near_link (coordinates ht) (f i) ((z i x).mp hx)) z s
  refine ⟨V,d,b,fun i => T.junction d b i (f i) ?_⟩
  exact fun x hx => a i x ((z i x).mpr hx)

end Brunnian.AppendixTube.Tubes
