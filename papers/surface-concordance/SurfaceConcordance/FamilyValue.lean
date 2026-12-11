import SurfaceConcordance.FamilySum
import SurfaceConcordance.FamilySheet

/-! One lift, one collection of coordinates, and all pairs of indices.
The original bands and their based core paths precede the chosen charts. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (Euc 3) M] [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (i : C(X,W)) (hi : Function.Injective i)
    (e : ℕ+ → C(M × ℝ,X)) (b : ℕ+ → Cylinder → M) (O : ℕ+ → Set X)
    (s : S) {w : W} (a : Path w (i (f s)))
    (C : SubgroupCover w (surfaceImage (i.comp f) s a))
    (t : ℕ+ → FundamentalGroup W w)
    (core : ∀ n, IsCore (e n) (b n) i f s a (t n))
    (nontriv : ∀ n, t n ∉ surfaceImage (i.comp f) s a)

def preferred (J : Finset ℕ+) : C(S,C.Total) :=
  sheet B disj J sm ef i C.projection C.covering (C.preferred (i.comp f) s a)
    (C.preferred_spec (i.comp f) s a).2.1

theorem preferred_projects (J : Finset ℕ+) :
    (C.projection : C.Total → W) ∘ preferred B disj sm ef i s a C J =
      i.comp (member B J disj sm ef) :=
  projects B disj J sm ef i _ C.covering _ (C.preferred_spec (i.comp f) s a).2.1

def vector :=
  C.vectorEquiv (qLiftInAmbient i hi (track B L R disj sm ef)
    C.projection C.point C.covering (preferred B disj sm ef i s a C L)
    (preferred_projects B disj sm ef i s a C L)
    (member_injective B disj L sm ef) (member_injective B disj R sm ef)
    (generic B disj L R sm ef))

include core nontriv in
theorem values (adapt : ∀ n, Adapted (B n) (e n) (b n) (O n)) :
    ∃ D : ℕ+ → Coordinate (surfaceImage (i.comp f) s a),
      (∀ n, (D n).val = label _ (t n)) ∧
      ∀ L R : Finset ℕ+, vector B disj L R sm ef i hi s a C =
        ∑ n ∈ L ∆ R, Finsupp.single (D n) 1 := by
  rcases C with @⟨E,top,pc,p,hp,u,hw,im⟩
  subst w
  let C : SubgroupCover (p u) (surfaceImage (i.comp f) s a) := ⟨E,p,hp,u,rfl,im⟩
  let F := C.preferred (i.comp f) s a
  have hf : (p : E → W) ∘ F = i.comp f := (C.preferred_spec (i.comp f) s a).2.1
  have st : F s = (preferredPoint p hp u (i.comp f) s a).val :=
    (C.preferred_spec (i.comp f) s a).1
  have he : FundamentalGroup.mapOfEq p (rfl : p u = p u) = FundamentalGroup.map p u := by
    ext z
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  have eqH : pointedSubgroup p u = surfaceImage (i.comp f) s a := by
    rw [he] at im
    exact im
  let α := fun n => PathConnectedSpace.somePath u (F ((B n).site 0))
  have lab (n) : label (pointedSubgroup p u) ((B n).basedCore i p hp F hf (α n)) =
      label _ (t n) := ((B n).label_at_center i p hp F hf (α n)).symm.trans
    ((adapt n).core_label i hi p hp u s a F hf st ef.isEmbedding.injective (t n) (core n))
  have nt (n) : (B n).basedCore i p hp F hf (α n) ∉ pointedSubgroup p u := by
    intro bad
    apply nontriv n
    rw [← eqH]
    exact (label_identity_iff _ _).mp ((lab n).symm.trans ((label_identity_iff _ _).mpr bad))
  let d := fun n => (B n).coordinate i p hp F hf (α n) (nt n)
  have one (n) := single_transport C (t n) (Finsupp.single (d n) 1) ⟨d n,lab n,rfl⟩
  choose D hD hs using one
  refine ⟨D,hD,fun L R => ?_⟩
  have h := sum_from_lifts B disj L R sm ef i hi p u hp F hf α nt
    (sheet B disj L sm ef i p hp F hf) (projects B disj L sm ef i p hp F hf)
    (hit B disj L R sm ef i p hp F hf)
  refine (congrArg C.vectorEquiv h).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun n _ => hs n)

end SurfaceConcordance.Band.Family
