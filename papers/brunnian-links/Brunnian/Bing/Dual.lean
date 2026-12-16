module

public import Brunnian.Bing.Normals
public import Brunnian.Bing.Orbit
public import Brunnian.Links.Models

/-!
# Meridians dual to disjoint spanning balls

The proposition here is the single-passage version of Seifert–van
Kampen. Cutting the complement of the boundaries along the open balls
gives a simply connected region. Choose common whiskers in that region
and one final whisker to the ambient basepoint. Each identified pair
of faces gives one free generator. It is a meridian, as seen near the
rim of the ball. An arc crossing just once represents this generator
or its inverse according to its passage through the oriented faces.

We take the generator associated to passage in the negative direction.
Thus a positive derivative on an arc parametrized from a to b gives a
positive generator for its *reverse*, the convention of `arc`. The
statement concerns one crossing at a time. Its proof from the cut
open cover is given in `Brunnian.Bing.DualBasis`.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function

variable {ι : Type} {X : Four}

/-- Exactly one transverse intersection in the indicated interval.
A path in the open link complement misses the boundary of every disk. -/
structure SinglePass (B : ι → Region) (F : ι → V → ℝ) (γ : C(ℝ,X.pts))
    (i : ι) (a b t s : ℝ) : Prop where
  inside : t ∈ Ioo a b
  hit : ∀ j u, u ∈ Icc a b → ((γ u).val ∈ B j ↔ j = i ∧ u = t)
  transverse : HasDerivAt (fun u => F i (γ u).val) s t
  nonzero : s ≠ 0

/-- Cut-system form of the groupoid van Kampen theorem. All whiskers
and the meridian basis are fixed before quantifying over arcs. -/
def DualMeridians : Prop :=
  ∀ {ι : Type} [Finite ι] (L : LinkData ι) (b : ι → V → V) (F : ι → V → ℝ),
    (∀ i, IsEmb (b i) (disk 3) (sphere 4)) →
    Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)) →
    (∀ i, b i '' sphere 2 = L.L i) →
    (∀ i, Coorients (F i) (b i '' disk 3)) →
      ∃ (m : FreeGroup ι ≃* L.O.π) (δ : Basings L.O), MeridianBasis L.O L.u m ∧
        ∀ {γ : C(ℝ,L.O.pts)} {i : ι} {a c t s : ℝ},
          SinglePass (fun j => b j '' disk 3) F γ i a c t s →
            arc δ γ a c = m (if 0 < s then FreeGroup.of i else (FreeGroup.of i)⁻¹)

end Brunnian.Bing
