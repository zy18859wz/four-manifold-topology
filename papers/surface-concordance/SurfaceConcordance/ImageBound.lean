import SurfaceConcordance.ImageSupport
import Mathlib.Data.Finset.SymmDiff

/-! Section 7.3. Both inequalities for actual generic image tracks,
using a specified realizing track and embedded terminal corrections. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped symmDiff
universe u
namespace Geometric
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) (JZ : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HW W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace HZ Z] [IsManifold JZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [ConnectedSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (asph : HasContractibleCover Z) (M : Sum.Decomposition W w Z z P p Old)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    {f : C(S,space J W)} {v : S} (hw : w ∈ J.interior W) {b : Path w (f v).val}
    (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
    (ef : InteriorEmbedding J f)


variable {g : C(S,space J W)} (eg : InteriorEmbedding J g)
    (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (inside : surfaceImage ((inclusion J W).comp f) v b ≤ Old)
    (D : ℕ+ ↪ Coordinate (surfaceImage ((inclusion J W).comp f) v b))
    (old : ∀ i a, label (surfaceImage ((inclusion J W).comp f) v b) a = (D i).val → a ∈ Old)
    (L R : Finset ℕ+) (T : Track f g)
    (mark : m.IsMarked (T.intoAmbient (inclusion J W)))
    (value : ambientMarkedValue J C ef eg T =
      ∑ i ∈ L ∆ R, Finsupp.single (D i) 1)

include JZ asph M os o hw hn genus pi inside old mark value in
theorem old_coordinates_present (B : Track f g) (hb : m.IsMarked (B.intoAmbient (inclusion J W))) :
    (L ∆ R).map D ⊆ (ambientMarkedValue J C ef eg B).support := by
  classical
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
  have inv := (corollary_6_3 J JZ asph M os o hw C ef hn genus pi inside (D i) (old i)).2
    g eg m B T hb mark
  rw [Finsupp.mem_support_iff,inv,value,Finset.sum_apply']
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ ne
    exact Finsupp.single_eq_of_ne (Ne.symm (D.injective.ne ne))

include JZ asph M os o hw hn genus pi inside old mark value in
theorem image_lower_bound (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞)
    (A : Track f (g.comp (homeoMap φ.toHomeomorph))) (reg : InteriorGeneric J A)
    (B : Track (g.comp (homeoMap φ.toHomeomorph)) g) (emb : Function.Injective B.map)
    (hb : m.IsMarked ((Concat.concat A B).intoAmbient (inclusion J W))) :
    ((L ∆ R).card : ℕ∞) ≤ totalCrossings A := by
  letI := euclidean J W
  letI := manifold J W
  have sub := old_coordinates_present J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark value _ hb
  have bd := Finset.card_le_card sub
  rw [Finset.card_map] at bd
  exact (Nat.cast_le.mpr bd).trans (support_after_append J C ef eg A B reg
    (eg.isEmbedding.injective.comp φ.injective) (eg.contMDiff.comp φ.contMDiff) emb)

/-- For manifolds with boundary use the induced smooth atlas on the interior.
The infimum still ranges over every terminal diffeomorphism and every
off-diagonal transverse map, with no markedness condition. -/
def interiorMinimum (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
    (f g : C(S,space J W)) : ℕ∞ :=
  letI := euclidean J W
  cW f g

include JZ asph M os o hw hn genus pi inside old mark value in
theorem image_minimum_of_corrections
    (reg : InteriorGeneric J T) (count : totalCrossings T = ((L ∆ R).card : ℕ∞))
    (correction : ∀ φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞,
      ∀ A : Track f (g.comp (homeoMap φ.toHomeomorph)), InteriorGeneric J A →
        ∃ B : Track (g.comp (homeoMap φ.toHomeomorph)) g, Function.Injective B.map ∧
          m.IsMarked ((Concat.concat A B).intoAmbient (inclusion J W))) :
    interiorMinimum J f g = ((L ∆ R).card : ℕ∞) ∧
    (letI := euclidean J W
     IsLeast (imageCounts f g) ((L ∆ R).card : ℕ∞)) := by
  letI := euclidean J W
  have least : IsLeast (imageCounts f g) ((L ∆ R).card : ℕ∞) := by
    refine ⟨count ▸ value_mem T reg,?_⟩
    rintro _ ⟨φ,A,h,rfl⟩
    obtain ⟨B,bi,hb⟩ := correction φ A h
    exact image_lower_bound J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark value φ A h B bi hb
  exact ⟨least.csInf_eq,least⟩

end Geometric
end SurfaceConcordance
