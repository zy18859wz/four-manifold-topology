import SurfaceConcordance.ImageCircles

/-! Transverse detection on the *specified* sheet of the dual. A transverse
intersection number upstairs forces the correct endpoint in a nonnormal cover. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Mod-two homotopy invariance for the diagonal, in charts pulled back
along a local homeomorphism. A map homotopic off the diagonal has even
transverse count. No compactness of the target or immersion is needed. -/
axiom External.displaceable_parity {L X Y : Type*} [TopologicalSpace L]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace L] [T2Space L]
    [SecondCountableTopology L] [T2Space Y] [T2Space X] [SecondCountableTopology X]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {U : Type*} [TopologicalSpace U] (J : ModelWithCorners ℝ A U)
    [ChartedSpace U L] [ChartedSpace B X] [IsManifold J ∞ L] [BoundarylessManifold J L]
    [IsManifold 𝓘(ℝ,B) ∞ X] (dim : Module.finrank ℝ A = Module.finrank ℝ B)
    (p : C(Y,X)) (loc : IsLocalHomeomorph (p : Y → X)) (u v u' : C(L,Y))
    (su : ContMDiff J 𝓘(ℝ,B) ∞ (p ∘ u)) (sv : ContMDiff J 𝓘(ℝ,B) ∞ (p ∘ v))
    (tr : ∀ z, u z = v z → NormalSurjective J 𝓘(ℝ,B) (p ∘ u) (p ∘ v) z)
    (hom : u.Homotopic u') (apart : ∀ z, u' z ≠ v z) :
    Even (Nat.card {z // u z = v z})

namespace Geometric
open Interior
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

include projD ed ef uniqueF meetsF regular in
theorem dual_meets_terminal (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) :
    ∃ s t, (A.intoAmbient (inclusion J W)).terminalLift C.projection C.covering
      (C.preferred ((inclusion J W).comp f) v b)
      (C.preferred_spec ((inclusion J W).comp f) v b).2.1 s = D t := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let U := J.interior W
  let p := C.projection
  let hp := C.covering
  let F := C.preferred ((inclusion J W).comp f) v b
  let hf := (C.preferred_spec ((inclusion J W).comp f) v b).2.1
  let R := restricted p F hf
  let hR := restricted_eq p F hf
  let q := proj U p
  let hq := hp.restrictPreimage U
  let _ := covered_hausdorff hp
  let V := restricted p D projD
  let T := A.terminalLift q hq R hR
  let u : C(S × K, pre U p) := R.comp .fst
  let u' : C(S × K, pre U p) := T.comp .fst
  let y : C(S × K, pre U p) := V.comp .snd
  have e : (q : pre U p → U) ∘ u = f ∘ Prod.fst := funext fun z => congrFun hR z.1
  have h : (q : pre U p → U) ∘ y = d ∘ Prod.snd :=
    funext fun z => congrFun (restricted_eq p D projD) z.2
  have eq (z : S × K) (a : u z = y z) : f z.1 = d z.2 :=
    (congrFun e z).symm.trans ((congrArg q a).trans (congrFun h z))
  obtain ⟨s,t,st⟩ := meetsF
  have pair : u (s,t) = y (s,t) := Subtype.ext st
  have only : Unique {z // u z = y z} := by
    refine ⟨⟨⟨(s,t),pair⟩⟩,fun z => Subtype.ext ?_⟩
    have a := eq z.val z.property
    have b' := eq (s,t) pair
    have E : f z.val.1 = f s := uniqueF ⟨⟨_,rfl⟩,⟨_,a.symm⟩⟩ ⟨⟨_,rfl⟩,⟨_,b'.symm⟩⟩
    exact Prod.ext (ef.isEmbedding.injective E)
      (ed.isEmbedding.injective (a.symm.trans (E.trans b')))
  by_contra! miss
  have apart (z) : u' z ≠ y z := by
    intro a
    have same := DFunLike.congr_fun ((A.intoAmbient (inclusion J W)).liftFrom_unique p hp F hf
      ((incl (pre U p)).comp (A.liftFrom q hq R hR))
      (fun z => congrArg Subtype.val (A.liftFrom_projects q hq R hR z))
      (fun s => congrArg Subtype.val (A.liftFrom_start q hq R hR s))) (z.1,1)
    exact miss z.1 z.2 (same.symm.trans (congrArg Subtype.val a))
  have hom : u.Homotopic u' := (A.homotopic_terminalLift q hq R hR).comp
    (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(S × K,S)))
  have par := External.displaceable_parity (B := Euc 4) ((𝓡 2).prod (𝓡 2))
    (by simp [Euc,Module.finrank_prod]) q hq.isLocalHomeomorph u y u'
    (by rw [e]; exact ef.contMDiff.comp contMDiff_fst)
    (by rw [h]; exact ed.contMDiff.comp contMDiff_snd)
    (by rw [e,h]; exact fun z hz => regular z (eq z hz)) hom apart
  simpa using par

include projD ed ef eg uniqueF uniqueG meetsF meetsG regular in
theorem dual_terminal (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) :
    (A.intoAmbient (inclusion J W)).terminalLift C.projection C.covering
      (C.preferred ((inclusion J W).comp f) v b)
      (C.preferred_spec ((inclusion J W).comp f) v b).2.1 =
      m.terminal.comp (homeoMap φ) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let i := inclusion J W
  have hi := (openEmbedding J W).injective
  apply EndMark.terminal_eq_of_intersection m φ (A.intoAmbient i) (hi.comp eg.isEmbedding.injective)
    (range (i.comp d)) (range D)
  · rintro _ ⟨t,rfl⟩
    exact ⟨t,(congrFun projD t).symm⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg D (ed.isEmbedding.injective (hi ((congrFun projD x).symm.trans
      (e.trans (congrFun projD y)))))
  · rintro _ ⟨⟨x,rfl⟩,⟨u,hu⟩⟩ _ ⟨⟨y,rfl⟩,⟨a,ha⟩⟩
    exact congrArg i (uniqueG (x:=g x) (y:=g y) ⟨⟨_,rfl⟩,⟨u,hi hu⟩⟩ ⟨⟨_,rfl⟩,⟨a,hi ha⟩⟩)
  · obtain ⟨s,t,h⟩ := meetsG
    exact ⟨s,t,h.symm⟩
  · obtain ⟨s,t,h⟩ := dual_meets_terminal J C ef d ed D projD uniqueF meetsF regular φ A
    exact ⟨s,t,h.symm⟩

end Geometric
end SurfaceConcordance
