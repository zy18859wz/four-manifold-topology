module

public import Brunnian.Level.Approximation
public import Brunnian.Level.Seifert

/-!
# Disjoint regular rays give a smooth boundary link

At a point of the selected sublevel, the original map differs from
1. The disjoint support condition therefore separates the whole
family of compact connected Seifert manifolds.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m}

theorem boundary_exact (approx : RelativeTransversality) (level : OrientedRegularLevel)
    (hn : 1 ≤ n) (F : Fin m → C(S (n+2),ℂ))
    (hs : ∀ i x, F i x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ (F i) y ∧
      Surjective (mvfderiv (𝓡 (n+2)) (F i) y))
    (hz : ∀ i x, F i x = 0 ↔ x ∈ L.component i)
    (sep : ∀ x i j, F i x ≠ 1 → F j x ≠ 1 → i = j) :
    ∃ V : Fin m → Seifert n, (Pairwise fun i j => Disjoint (V i).carrier (V j).carrier) ∧
      (∀ i, (V i).boundary = L.component i) ∧
      ∀ i x, F i x = 0 → ∀ᶠ y in 𝓝 x, y ∈ (V i).carrier ↔
        (F i y).im = 0 ∧ (F i y).re ≤ 0 := by
  choose G hG using fun i => prepare approx (F i) (hs i)
  have zero (i : Fin m) : {x | G i x = 0} = L.component i :=
    Set.ext fun x => ((hG i).zero x).trans (hz i x)
  have conn (i : Fin m) : IsConnected {x | G i x = 0} := by
    rw [zero]
    exact L.component_connected hn i
  choose V hb hc germ using fun i =>
    seifert_of_level_exact level (hG i).transverse (hG i).rank (conn i)
  refine ⟨V,?_,fun i => (hb i).trans (zero i),?_⟩
  · intro i j hne
    exact disjoint_left.mpr fun {x} hi hj =>
      hne (sep x i j ((hG i).away (hc i hi).2) ((hG j).away (hc j hj).2))
  intro i x hx
  filter_upwards [germ i x (((hG i).zero x).mpr hx),(hG i).agrees x hx] with y hy he
  rwa [he] at hy

theorem boundary (approx : RelativeTransversality) (level : OrientedRegularLevel)
    (hn : 1 ≤ n) (F : Fin m → C(S (n+2),ℂ))
    (hs : ∀ i x, F i x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ (F i) y ∧
      Surjective (mvfderiv (𝓡 (n+2)) (F i) y))
    (hz : ∀ i x, F i x = 0 ↔ x ∈ L.component i)
    (sep : ∀ x i j, F i x ≠ 1 → F j x ≠ 1 → i = j) :
    L.IsBoundaryLink := by
  obtain ⟨V,hV,hb,_⟩ := boundary_exact approx level hn F hs hz sep
  exact ⟨V,hV,hb⟩

end Brunnian.Level
