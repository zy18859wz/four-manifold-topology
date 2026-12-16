module

public import Brunnian.Euclidean.CapTube
public import Brunnian.Euclidean.Families
public import Brunnian.Paper.Appendix

/-!
# The exceptional sphere dimension

For the links of Theorem A the regular-level construction still
produces disjoint smooth Seifert manifolds in dimension four.
The category condition also holds. The exoticness conclusion
precludes disjoint spanning balls.
-/

@[expose] public section
namespace Brunnian
open Appendix Framing Bouquet

variable {m : ℕ} {L U : Link 2 m}

theorem Appendix.Link.ExoticSatellite.dimension_two
    (disks : FiniteDiskTheorem) (cl : RoseUniqueness)
    (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (h : L.ExoticSatellite U) :
    L.IsBoundaryLink ∧ CategoryOne L.Complement ∧ ¬ L.IsUnlink := by
  obtain ⟨D,_,e,_⟩ := h.models
  obtain ⟨T,ht,_⟩ := Euclidean.product_tubes (L := L) D.tubes (fun i => congrFun e.symm i)
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.link.components
  obtain ⟨H,he⟩ := h.link.topologicallyIsotopic
  obtain ⟨_,cat,R,_,_,_,_,_,_,_,_,V,W,r,a,_,_,_⟩ := seifert_construction disks cl sard level
    (by decide : 1 ≤ 2) hm h.link.unlink (H.atTime 1) he T ht
  exact ⟨a.boundaryLink,cat,fun u =>
    h.link.not_smoothlyIsotopic (Link.isotopy_of_unlinks disks u h.link.unlink)⟩

/-- The dimension restriction in Proposition A.1 is sharp, even for
boundary links of normalized category one with a free meridian basis. -/
theorem Paper.dimension_two (g : Library.Geometry) (s : Library.Smoothing)
    (d : Library.Doubles) (l : Library.Lifting) (t : Library.Surfaces) (r : Library.Rigidity)
    (disks : FiniteDiskTheorem) (cl : RoseUniqueness)
    (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (existsK : Euclidean.CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (A : ℕ → Link 2 m) (U : Link 2 m), Link.SatelliteFamily A U ∧
      ∀ i, (A i).TopologicallyIsotopic U ∧ ¬ (A i).SmoothlyIsotopic U ∧
        (A i).IsBoundaryLink ∧ CategoryOne (A i).Complement ∧ ¬ (A i).IsUnlink := by
  obtain ⟨A,B,h⟩ := Paper.infinite_links_exist_mathlib g s d l t r existsK m hm
  exact ⟨A,B,h,fun i => ⟨(h.individual i).link.topologicallyIsotopic,
    (h.individual i).link.not_smoothlyIsotopic,
    (h.individual i).dimension_two disks cl sard level⟩⟩

end Brunnian
