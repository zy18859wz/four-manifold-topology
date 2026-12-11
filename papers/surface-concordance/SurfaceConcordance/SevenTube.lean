import SurfaceConcordance.SevenTubeSmooth
import SurfaceConcordance.SevenTubeTransverse
import SurfaceConcordance.SevenTubeLoops

/-! Parametrized surface connected sum with a sphere, including change of
fundamental group maps, the access paths and the actual exterior. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Exterior Band
variable {S W : Type*}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ConnectedSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

/-- No common tube, arc, choice of meridian, or relative path representative
is part of the hypotheses. O restricts where the source may be changed, U
restricts the joining region in the ambient manifold. -/
theorem replace_by_sphere
    (f : C(S,W)) (g d : C(Round,W))
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (dis : Disjoint (range f) (range g))
    (s : S) (q t : Round) (meet : g q = d t)
    (single : (range g ∩ range d).Subsingleton)
    (tr : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (q,t))
    (O : Set S) (opO : IsOpen O) (hs : s ∈ O)
    (U : Set W) (op : IsOpen U) (pc : IsPathConnected U)
    (start : f s ∈ U) (finish : g (-q) ∈ U) (off : Disjoint (U ∪ range f) (range d)) :
    ∃ F : C(S,W), IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F ∧
      (∀ y,y ∉ O → F y = f y) ∧
      (∀ y,F y ≠ f y → f y ∈ U ∧ F y ∈ U ∪ range g) ∧
      (∀ x y : S,x ∉ O → y ∉ O → ∀ p : Path x y,∃ r : Path x y,
        p.Homotopic r ∧ ∀ u,F (r u) = f (r u)) ∧
      (∀ x : S,x ∉ O → ∀ e : F x = f x,FundamentalGroup.mapOfEq F e = FundamentalGroup.map f x) ∧
      F s = d t ∧ (range F ∩ range d).Subsingleton ∧
      NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (F ∘ Prod.fst) (d ∘ Prod.snd) (s,t) ∧
      (Nonempty (Tube F) ∧ ∀ (T : Tube F) (x : Outside T.body),
        Function.Bijective (FundamentalGroup.map (Sum.inclusion (Outside T.body)) x)) ∧
      ∃ j : V → S,j 0 = s ∧ Function.Injective j ∧ Patch.Etale (n:=2) j ∧ range j ⊆ O ∧
        ∃ B : Strip f g U j (pole q),(F : S → W) = B.replace := by
  letI : CompactSpace Round := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨j,js,hj,ej,sub⟩ := source_chart s O opO hs
  obtain ⟨γ⟩ := External.joining_arc f g hf hg dis U op pc (j 0) (pole q 0)
    (by rwa [js]) (by rwa [pole_zero])
  obtain ⟨B,_⟩ := External.interval_coordinates f g hf hg dis U op j (pole q) ej (pole_etale q) γ
  have ef := B.replace_smooth hj ej hf hg dis
  let F : C(S,W) := ⟨B.replace,ef.contMDiff.continuous⟩
  have out (x) (hx : x ∉ O) : x ∉ range B.site :=
    fun ⟨v,e⟩ => hx (sub ⟨B.a • v,e⟩)
  have unchanged (x) (hx : x ∉ B.site '' Metric.closedBall 0 2) : F x = f x := by
    by_contra h
    obtain ⟨v,rfl,hv,_⟩ := B.replace_changed h
    exact hx ⟨v,by simpa using hv,rfl⟩
  have inter : F s = d t := by
    rw [← js]
    exact (B.replace_center hj).trans meet
  have uniq : (range F ∩ range d).Subsingleton := B.dual_single d off single
  have reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (F ∘ Prod.fst) (d ∘ Prod.snd) (s,t) := by
    rw [← js]
    exact B.dual_regular hj ej ef.contMDiff hg.contMDiff d hd.contMDiff t tr
  refine ⟨F,ef,fun x hx => B.replace_off (out _ hx),fun _ h => B.confined h,?_,?_,
    inter,uniq,reg,exterior_inclusion F ef d hd s t inter uniq reg,j,js,hj,ej,sub,B,rfl⟩
  · intro x y hx hy p
    obtain ⟨r,e,a⟩ := path_outside B.site (B.site_inj hj) (B.site_etale ej) x y
      (out x hx) (out y hy) p
    exact ⟨r,e,fun u => unchanged _ (a u)⟩
  · intro x hx e
    exact disk_pi_one B.site (B.site_inj hj) (B.site_etale ej) F f x (out x hx) unchanged e

end SurfaceConcordance.Handle
