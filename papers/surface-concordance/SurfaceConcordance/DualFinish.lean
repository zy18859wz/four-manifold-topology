import SurfaceConcordance.DualIntersection
import SurfaceConcordance.ImageAction

/-! Lemma 2.14. No normalizer or regularity of the competitor is assumed.
The terminal correction is constructed as an actual collared embedded track. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

def reparametrizeTop (g : C(S,X)) (φ : S ≃ₜ S)
    (H : (homeoMap φ).Homotopy (ContinuousMap.id S)) :
    Track (g.comp (homeoMap φ)) g where
  map := (g.comp (Track.collaredLift H)).prodMk .snd
  bottom := Track.collarTime_zero.mono fun t ht s => by
    change (g (H (Track.collarTime t,s)),t) = _
    rw [ht,H.apply_zero]; rfl
  top := Track.collarTime_one.mono fun t ht s => by
    change (g (H (Track.collarTime t,s)),t) = _
    rw [ht,H.apply_one]; rfl
  interior _ _ l r := ⟨l,r⟩

theorem reparametrize_injective (g : C(S,X)) (gi : Function.Injective g) (φ : S ≃ₜ S)
    (H : (homeoMap φ).Homotopy (ContinuousMap.id S))
    (slices : ∀ t, ∃ u : S ≃ₜ S, ∀ z, H (t,z) = u z) :
    Function.Injective (reparametrizeTop g φ H).map := by
  rintro ⟨x,t⟩ ⟨y,s⟩ h
  have e : t = s := congrArg Prod.snd h
  subst s
  have same : g (H (Track.collarTime t,x)) = g (H (Track.collarTime t,y)) := congrArg Prod.fst h
  obtain ⟨u,hu⟩ := slices (Track.collarTime t)
  rw [hu,hu] at same
  exact Prod.ext (u.injective (gi same)) rfl

section
variable {E W : Type*} [TopologicalSpace E] [TopologicalSpace W]
    (i : C(X,W)) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (g : C(S,X)) (G : C(S,E)) (hg : (p : E → W) ∘ G = i.comp g)
    (φ : S ≃ₜ S) (H : (homeoMap φ).Homotopy (ContinuousMap.id S))

theorem reparametrize_lift :
    ((reparametrizeTop g φ H).intoAmbient i).terminalLift p hp (G.comp (homeoMap φ))
      (funext fun s => congrFun hg (φ s)) = G := by
  have e := ((reparametrizeTop g φ H).intoAmbient i).liftFrom_unique p hp (G.comp (homeoMap φ))
    (funext fun s => congrFun hg (φ s)) (G.comp (Track.collaredLift H))
    (fun z => congrFun hg _) (fun z => congrArg G (Track.collaredLift_zero H z))
  exact ContinuousMap.ext fun z => (DFunLike.congr_fun e (z,1)).symm.trans
    (congrArg G (Track.collaredLift_one H z))
end

section
variable {W : Type*} [TopologicalSpace W] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    {f g : C(S,X)} (i : C(X,W)) {v : S} {w : W} {b : Path w (i (f v))}
    (C : SubgroupCover w (surfaceImage (i.comp f) v b)) (m : EndMark (i.comp f) (i.comp g) v b C)
    (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ)))

theorem reparametrize_marked
    (endpoint : (A.intoAmbient i).terminalLift C.projection C.covering
      (C.preferred (i.comp f) v b) (C.preferred_spec (i.comp f) v b).2.1 =
      m.terminal.comp (homeoMap φ)) (H : (homeoMap φ).Homotopy (ContinuousMap.id S)) :
    m.IsMarked ((Concat.concat A (reparametrizeTop g φ H)).intoAmbient i) := by
  rw [ambient_concat]
  exact (Track.terminalLift_concat C.projection C.covering
    (C.preferred_spec (i.comp f) v b).2.1 (funext fun s => congrFun m.projects (φ s))
    _ _ endpoint).trans (reparametrize_lift i C.projection C.covering g m.terminal m.projects φ H)

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]

theorem identity_class_of_endpoint {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom (i.comp f) v b))
    (endpoint : (A.intoAmbient i).terminalLift C.projection C.covering
      (C.preferred (i.comp f) v b) (C.preferred_spec (i.comp f) v b).2.1 =
      m.terminal.comp (homeoMap φ)) :
    ∃ H : (homeoMap φ).Homotopy (ContinuousMap.id S), ∀ t, ∃ u : S ≃ₜ S, ∀ z, H (t,z) = u z := by
  let a := i.comp f
  let F := C.preferred a v b
  have h := C.preferred_spec a v b
  have inj : Function.Injective (FundamentalGroup.map a v) := by
    intro r s e
    apply pi
    change surfaceHom a v b r = surfaceHom a v b s
    simp only [surfaceHom,MonoidHom.coe_mk,OneHom.coe_mk,e]
  have bij := (preferredLiftFundamentalEquiv C.projection C.covering C.point a v (C.access a v b)
    (C.image_at_mark a v b) F h.1 h.2.1 inj).bijective
  have hom := (A.intoAmbient i).homotopic_terminalLift C.projection C.covering F h.2.1
  rw [show (A.intoAmbient i).terminalLift C.projection C.covering F h.2.1 =
    m.terminal.comp (homeoMap φ) from endpoint] at hom
  let q := PathConnectedSpace.somePath v (φ v)
  obtain ⟨c,hc⟩ := inner_of_lift v φ m.homotopic hom q bij
  exact External.baer_isotopy v n hn genus φ q c hc
end

section
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g k : C(S,space J W)} {v : S} {w : W} {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
  (ef : InteriorEmbedding J f) (eg : InteriorEmbedding J g)
variable {K : Type*} [TopologicalSpace K] [ChartedSpace (Euc 2) K] [IsManifold (𝓡 2) ∞ K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
    (d : C(K,space J W)) (ed : InteriorEmbedding J d)
    (D : C(K,C.Total)) (projD : (C.projection : C.Total → W) ∘ D = (inclusion J W).comp d)
    (uniqueF : (range f ∩ range d).Subsingleton) (uniqueG : (range g ∩ range d).Subsingleton)
    (meetsF : ∃ s t, C.preferred ((inclusion J W).comp f) v b s = D t)
    (meetsG : ∃ s t, m.terminal s = D t)
    (regular : letI := euclidean J W
               ∀ z : S × K, f z.1 = d z.2 →
                 NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z)

include projD ed ef eg uniqueF uniqueG meetsF meetsG regular in
theorem lemma_2_14 {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) :
    (A.intoAmbient (inclusion J W)).terminalLift C.projection C.covering
        (C.preferred ((inclusion J W).comp f) v b)
        (C.preferred_spec ((inclusion J W).comp f) v b).2.1 =
        m.terminal.comp (homeoMap φ) ∧
    ∃ H : (homeoMap φ).Homotopy (ContinuousMap.id S),
      (∀ t, ∃ u : S ≃ₜ S, ∀ z, H (t,z) = u z) ∧
      Function.Injective (reparametrizeTop g φ H).map ∧
      m.IsMarked ((Concat.concat A (reparametrizeTop g φ H)).intoAmbient (inclusion J W)) ∧
      totalCrossings (Concat.concat A (reparametrizeTop g φ H)) = totalCrossings A ∧
      (Function.Injective A.map → Function.Injective (Concat.concat A (reparametrizeTop g φ H)).map) := by
  letI := euclidean J W
  letI := manifold J W
  have endpt := dual_terminal J C ef eg m d ed D projD uniqueF uniqueG meetsF meetsG regular φ A
  obtain ⟨H,hH⟩ := identity_class_of_endpoint (inclusion J W) C m φ A hn genus pi endpt
  have inj := reparametrize_injective g eg.isEmbedding.injective φ H hH
  have seam := eg.isEmbedding.injective.comp φ.injective
  exact ⟨endpt,H,hH,inj,reparametrize_marked (inclusion J W) C m φ A endpt H,
    total_append A _ seam inj,fun h => Concat.injective_concat A _ seam h inj⟩
end
end Geometric
end SurfaceConcordance
