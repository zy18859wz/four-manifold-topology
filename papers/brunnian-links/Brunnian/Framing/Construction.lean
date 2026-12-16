module

public import Brunnian.Framing.Main
public import Brunnian.Framing.PositiveBasis
public import Brunnian.AppendixTube.Main

/-!
# The construction in Appendix A

The data refer to one simultaneous choice of framing and one map.
The open complement and the compact exterior have the same mixed
wedge type. The meridians can be based with positive signs on the
actual faces of the compact exterior. The disjoint Seifert manifolds
meet smaller closed tubes in radial cylinders, with a common radius.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function Appendix EdgeCover Bouquet
open scoped ContinuousMap

variable {n m : ℕ} {L U : Link n m}

/-- Includes two-spheres when given product coordinates. -/
theorem seifert_construction (disks : FiniteDiskTheorem)
    (cl : RoseUniqueness) (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (hm : 0 < m) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support)
    (T : AppendixTube.Tubes L) (ht : T.Smooth) :
    Nonempty (L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) ∧
    CategoryOne L.Complement ∧
    ∃ R : AppendixTube.Tubes L, R.Smooth ∧ R.exterior = T.exterior ∧
      (∀ i, R.tube i = T.tube i) ∧
      Nonempty (R.X ≃ₕ Wedge (clusterBase n m) (Fin m)) ∧
      ∃ d : MeridianMap L, Bijective (FundamentalGroup.mapOfEq d.f d.base) ∧
        (∀ i, ((d.f.comp R.incl).comp (R.face i)).Homotopic (project n i)) ∧
        (∀ b u, PositiveBasis R (d.f.comp R.incl) b u) ∧
        ∃ (V W : Fin m → Seifert n) (r : ℝ), R.Reassembled V r ∧
          (∀ i, (W i).carrier = R.piece V r i) ∧ (∀ i, (W i).boundary = R.edge i r) ∧
          (Pairwise fun i j => Disjoint (W i).carrier (W j).carrier) := by
  obtain ⟨d⟩ := pair_meridians disks hn hU e he
  obtain ⟨w⟩ := wedge_of_pair disks hm hU e he
  obtain ⟨R,hr,hx,htube,p⟩ := projections cl T ht d hn w
  exact ⟨⟨w⟩,category_one_of_wedge hm w,R,hr,hx,htube,⟨R.equiv.trans w⟩,d,
    d.isomorphism hn w,p,positive_basis R d hn w p,R.realized sard level hn hr (d.f.comp R.incl) p⟩

end Brunnian.Framing
