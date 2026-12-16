module

public import Brunnian.Euclidean.Transfer
public import Brunnian.StandardSphere.Link
public import Brunnian.Appendix.Meridians
public import Brunnian.Links.Models

/-!
# Open subsets of round spheres

In particular, the open complement of a smooth link carries its induced
Mathlib manifold structure. The coordinate model realizes that manifold
and all of its points, independently of how its components are based.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology TopologicalSpace Appendix StandardSphere
open scoped Manifold ContDiff

namespace Euclidean
variable {n : ℕ}

def round (hn : n < 10) : Realization (𝓡 n) (S n) (sphere n) where
  c := point
  emb := point_embedding hn
  image := full hn
  smooth := point_smooth n
  retract x := ⟨_,radial_open hn,point_radial hn x,_,radial_smooth hn x,
    fun y _ => radial_point hn x y⟩

def openSphere (hn : n < 10) (U : Opens (S n)) :
    Realization (𝓡 n) U (point '' (U : Set (S n))) :=
  (round hn).restrict U

theorem complement_image (hn : n < 10) (L : Set (S n)) :
    point '' Lᶜ = sphere n \ point '' L := by
  rw [show Lᶜ = univ \ L by ext; simp,image_sdiff (point_inj hn),image_univ,full hn]

end Euclidean

namespace Appendix.Link
variable {n k m : ℕ}

/-- The actual open subset, with its inherited smooth structure. -/
def domain (L : Link n m) : Opens (S (n+2)) :=
  ⟨L.supportᶜ,(isClosed_iUnion_of_finite L.component_closed).isOpen_compl⟩

theorem domain_image (L : Link n m) (hn : n+2 < 10) :
    point '' (L.domain : Set (S (n+2))) = sphere (n+2) \ ⋃ i, L.coordinates i := by
  rw [L.coordinates_support]
  exact Euclidean.complement_image hn L.support

def complementModel (L : Link n m) (hn : n+2 < 10) :
    Euclidean.Realization (𝓡 (n+2)) L.domain (sphere (n+2) \ ⋃ i, L.coordinates i) :=
  { Euclidean.openSphere hn L.domain with
    image := (Euclidean.openSphere hn L.domain).image.trans (L.domain_image hn) }

theorem complementModel_apply (L : Link n m) (hn : n+2 < 10) (x : L.domain) :
    (L.complementModel hn).c x = point x.val := rfl

theorem complement_diff_iff (L : Link n m) (U : Link n k) (hn : n+2 < 10) :
    Diffeomorphic (sphere (n+2) \ ⋃ i, L.coordinates i)
      (sphere (n+2) \ ⋃ i, U.coordinates i) ↔
    Nonempty (L.domain ≃ₘ⟮𝓡 (n+2),𝓡 (n+2)⟯ U.domain) :=
  (L.complementModel hn).diffeomorphic_iff (U.complementModel hn)

def modelOf (L : Link 2 m) (D : LinkData (Fin m)) (e : L.coordinates = D.L) :
    Euclidean.Realization (𝓡 4) L.domain D.O.pts :=
  { L.complementModel (by decide) with
    image := (L.complementModel (by decide)).image.trans (by rw [e,D.open_eq]) }

theorem modelOf_apply (L : Link 2 m) (D : LinkData (Fin m)) (e : L.coordinates = D.L)
    (x : L.Complement) : ((L.modelOf D e).homeo x).val = point x.val := rfl

end Appendix.Link
end Brunnian
