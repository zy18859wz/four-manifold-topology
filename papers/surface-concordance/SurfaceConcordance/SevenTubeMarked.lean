import SurfaceConcordance.SevenExterior
import SurfaceConcordance.SevenPatchLoops
import SurfaceConcordance.SevenBallFrame
import SurfaceConcordance.FamilyDual

/-! Moving the basepoint is unnecessary. Use the original constant
marking and one common access path to the attachment center. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band Band.Family Exterior CircleCount GraphBuild.Stabilize
open scoped symmDiff
variable {S W : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]


abbrev Index := Finset ℕ+

def based {f : C(S,W)} {v : S} {w : W} (e : f v = w) : Path w (f v) :=
  (Path.refl w).cast rfl e

theorem eq_map {f : C(S,W)} {v : S} {w : W} (e : f v = w) :
    surfaceHom f v (based e) = FundamentalGroup.mapOfEq f e := by
  subst w
  change surfaceHom f v (Path.refl (f v)) = FundamentalGroup.mapOfEq f rfl
  rw [map_at_refl]
  ext a
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- The map at every member equals the actual map of the original f. -/
theorem based_members {f F : C(S,W)} (B : ℕ+ → Patch F)
    (dis : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ n,(B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (v : S) (fix : ∀ n,v ∉ (B n).active) (e : F v = f v)
    (pi : FundamentalGroup.mapOfEq F e = FundamentalGroup.map f v) (L : Index) :
    ∃ b : member B L dis sm ef v = f v,FundamentalGroup.mapOfEq (member B L dis sm ef) b =
      FundamentalGroup.map f v := by
  have eq (I : Index) : member B I dis sm ef v = f v := (base_fixed B I I v fix 0).trans e
  have h := constant_hom (track B ∅ L dis sm ef) v (based (eq ∅)) (based (eq L))
    (fun _ => rfl) (fun _ => rfl) (fun r => (base_fixed B ∅ L v fix r).trans e)
  rw [eq_map,eq_map] at h
  refine ⟨eq L,h.symm.trans ?_⟩
  have aux (G : C(S,W)) (a : G v = f v) (hG : G = F) :
      FundamentalGroup.mapOfEq G a = FundamentalGroup.map f v := by subst G; exact pi
  exact aux _ _ (member_empty B dis sm ef)

/-- Each preferred lift uses the marking at the original basepoint.
All meet one actual point over the common geometric intersection. -/
theorem same_lift (M : Index → C(S,W)) (f : C(S,W)) (v s : S)
    (eq : ∀ L,M L v = f v)
    (pi : ∀ L,FundamentalGroup.mapOfEq (M L) (eq L) = FundamentalGroup.map f v)
    (p : Path v s) (fixed : ∀ L t,M L (p t) = M ∅ (p t))
    (C : SubgroupCover (f v) (surfaceImage f v (Path.refl (f v)))) :
    ∃ (e : ∀ L,surfaceImage f v (Path.refl (f v)) = surfaceImage (M L) v (based (eq L)))
      (w : C.Total),C.projection w = M ∅ s ∧
        ∀ L,(remarked C (e L)).preferred (M L) v (based (eq L)) s = w := by
  have e (L) : surfaceImage f v (Path.refl (f v)) = surfaceImage (M L) v (based (eq L)) := by
    unfold surfaceImage
    rw [map_at_refl,eq_map,pi]
  let l (L) : C(S,C.Total) := (remarked C (e L)).preferred (M L) v (based (eq L))
  have proj (L) (x) : C.projection (l L x) = M L x :=
    congrFun ((remarked C (e L)).preferred_spec (M L) v (based (eq L))).2.1 x
  have start (L) : l L v = C.point :=
    preferred_constant (M L) v (based (eq L)) (fun _ => rfl) (remarked C (e L))
  refine ⟨e,l ∅ s,proj ∅ s,?_⟩
  intro L
  have left : C.projection ∘ (l L ∘ p) = C.projection ∘ (l ∅ ∘ p) :=
    funext fun u => (proj L _).trans ((fixed L u).trans (proj ∅ _).symm)
  have E := C.covering.eq_of_comp_eq ((l L).continuous.comp p.continuous)
    ((l ∅).continuous.comp p.continuous) left 0
    (by simp only [Function.comp_apply,p.source,start])
  have h : l L (p 1) = l ∅ (p 1) := congrFun E 1
  rwa [p.target] at h

end SurfaceConcordance.Handle
