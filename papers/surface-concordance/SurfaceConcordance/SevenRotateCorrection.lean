import SurfaceConcordance.SevenRotateSplit
import SurfaceConcordance.FamilyAmbient

/-! Construct the correcting embedded track for an arbitrary image track
ending on a member of the horizontal family. No time condition is imposed. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X N : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace N]

theorem based_injective {g : C(S,X)} {v : S} {w : X} (b : Path w (g v))
    (cb : ∀ t, b t = w) (pi : Function.Injective (surfaceHom g v b)) :
    Function.Injective (FundamentalGroup.map g v) := by
  have eq : w = g v := (cb 1).symm.trans b.target
  subst w
  have e : b = Path.refl (g v) := Path.ext (funext cb)
  subst b
  intro a c h
  exact pi (by rw [bare,bare,h])

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]

theorem correct_at {u g : C(S,N × Ang)} {v : S} {w : N × Ang}
    (a : Path w (g v)) (ca : ∀ t, a t = w)
    (H : Subgroup (FundamentalGroup N w.1))
    (selfN : Subgroup.normalizer (H : Set _) = H)
    (surf : surfaceImage g v a =
      (H.prod (⊥ : Subgroup (FundamentalGroup Ang w.2))).map (assemble w).toMonoidHom)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map g v))
    {x : N × Ang} {b : Path x (u v)} (C : SubgroupCover x (surfaceImage u v b))
    (m : EndMark u g v b C) (T : Track u g) (mark : m.IsMarked T)
    (gi : Function.Injective g) (φ : S ≃ₜ S) (A : Track u (g.comp (homeoMap φ))) :
    ∃ B : Track (g.comp (homeoMap φ)) g, Function.Injective B.map ∧
      m.IsMarked (Concat.concat A B) ∧
      totalCrossings (Concat.concat A B) = totalCrossings A ∧
      (Function.Injective A.map → Function.Injective (Concat.concat A B).map) := by
  have eq : w = g v := (ca 1).symm.trans a.target
  subst w
  have e : a = Path.refl (g v) := Path.ext (funext ca)
  subst a
  let j := (assemble (g v)).toMonoidHom
  let K := FundamentalGroup Ang (g v).2
  have surface : (FundamentalGroup.map g v).range = (H.prod (⊥ : Subgroup K)).map j := by
    have hom : surfaceHom g v (Path.refl (g v)) = FundamentalGroup.map g v :=
      MonoidHom.ext (bare g v)
    exact (congrArg MonoidHom.range hom).symm.trans surf
  have norm : Subgroup.normalizer ((FundamentalGroup.map g v).range : Set _) =
      (H.prod (⊤ : Subgroup K)).map j := by
    rw [surface,← Subgroup.map_normalizer_eq_of_bijective _
      (show Function.Bijective j from (assemble _).bijective),
      ProductSubgroup.normalizer_prod_one,selfN]
  exact product_correction (ContinuousMap.id _) (f:=u) (g:=g) v H j surface norm
    (rotate_trace g gi v) hn genus pi C m T mark gi φ A

attribute [local instance] productAtlas
variable [ChartedSpace (Euc 3) N]
    {f : C(S,N)} (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ n, (B n).Smooth)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (zero f))
    (v : S) (away : ∀ n, v ∉ (B n).active)
    (pi : Function.Injective (FundamentalGroup.map f v))
    (selfN : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)

omit [SecondCountableTopology S] [CompactSpace S] in
include pi away in
theorem member_pi (L : Finset ℕ+) :
    Function.Injective (FundamentalGroup.map (member B L disj sm ef) v) := by
  let a := constant_access B disj L sm ef (ContinuousMap.id _) v away
  refine based_injective a (fun _ => rfl) ?_
  exact (hom_member B disj L sm ef (ContinuousMap.id _) v away) ▸ horizontal_inj pi

omit [SecondCountableTopology S] [CompactSpace S] in
include away in
theorem member_based_group (L : Finset ℕ+) :
    let a := constant_access B disj L sm ef (ContinuousMap.id _) v away
    surfaceImage (member B L disj sm ef) v a =
      ((baseGroup f v).prod (⊥ : Subgroup (FundamentalGroup Ang 0))).map
        (assemble (zero f v)).toMonoidHom :=
  (image_member B disj L sm ef (ContinuousMap.id _) v away).symm.trans (horizontal_range f v)

include pi away selfN in
theorem member_correction (L R : Finset ℕ+) {n : ℕ} (hn : 1 ≤ n)
    (genus : HasSurfaceGenus v n) {x : N × Ang} {b : Path x (member B L disj sm ef v)}
    (C : SubgroupCover x (surfaceImage (member B L disj sm ef) v b))
    (m : EndMark (member B L disj sm ef) (member B R disj sm ef) v b C)
    (mark : m.IsMarked (track B L R disj sm ef))
    (φ : S ≃ₜ S) (A : Track (member B L disj sm ef) ((member B R disj sm ef).comp (homeoMap φ))) :
    ∃ K : Track ((member B R disj sm ef).comp (homeoMap φ)) (member B R disj sm ef),
      Function.Injective K.map ∧ m.IsMarked (Concat.concat A K) ∧
      totalCrossings (Concat.concat A K) = totalCrossings A ∧
      (Function.Injective A.map → Function.Injective (Concat.concat A K).map) := by
  exact correct_at (u:=member B L disj sm ef) (g:=member B R disj sm ef) (v:=v)
    (constant_access B disj R sm ef (ContinuousMap.id _) v away) (fun _ => rfl)
    (baseGroup f v) selfN (member_based_group B disj sm ef v away R) hn genus
    (member_pi B disj sm ef v away pi R) C m _ mark (member_injective B disj R sm ef) φ A

end SurfaceConcordance.GraphBuild.Separation.Rotate
