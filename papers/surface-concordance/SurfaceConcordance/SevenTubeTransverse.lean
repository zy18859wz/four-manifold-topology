import SurfaceConcordance.SevenTubeReplace

/-! The punctured factor sphere retains its unique transverse intersection
with a dual avoiding the chosen open set and the original surface. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Strip
open Exterior Band
variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace V S] [ChartedSpace (Euc 4) W]
  {f : C(S,W)} {g : C(Round,W)} {U : Set W} {j : V → S} {q : Round}
  (B : Strip f g U j (pole q))

theorem dual_single (d : C(Round,W)) (off : Disjoint (U ∪ range f) (range d))
    (single : (range g ∩ range d).Subsingleton) :
    (range B.replace ∩ range d).Subsingleton := by
  have sub : range B.replace ∩ range d ⊆ range g ∩ range d := by
    rintro _ ⟨⟨y,rfl⟩,h⟩
    have hy : B.replace y ≠ f y :=
      fun e => Set.disjoint_left.mp off (.inr ⟨y,e.symm⟩) h
    exact ⟨(B.confined hy).2.resolve_left (fun k => Set.disjoint_left.mp off (.inl k) h),h⟩
  exact fun _ hx _ hy => single (sub hx) (sub hy)

theorem cap_derivative (hj : Function.Injective j) (ej : Patch.Etale (n:=2) j)
    (hs : ContMDiff (𝓡 2) (𝓡 4) ∞ B.replace) (hg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (v : TangentSpace (𝓡 2) q) :
    ∃ w : TangentSpace (𝓡 2) (j 0),
      (show Euc 4 from mfderiv (𝓡 2) (𝓡 4) B.replace (j 0) w) =
        mfderiv (𝓡 2) (𝓡 4) g q v := by
  have germ : B.replace ∘ B.site =ᶠ[𝓝 (0:V)] g ∘ cap q B.b := by
    filter_upwards [Metric.closedBall_mem_nhds (0:V) (by norm_num : (0:ℝ) < 1)] with x hx
    exact (B.replace_site hj _).trans (B.model_cap (by simpa using hx))
  have hs0 : B.site 0 = j 0 := by simp [site]
  let h := cap_etale q B.pos'
  have onto : Function.Surjective (fun z : TangentSpace (𝓡 2) (0:V) =>
      (show V from mfderiv (𝓡 2) (𝓡 2) (cap q B.b) 0 z)) := h.onto 0
  obtain ⟨u,hu⟩ := onto v
  have l := mfderiv_comp_apply_of_eq (0:V) (hs.mdifferentiable (by simp) (j 0))
    ((B.site_etale ej).smooth.mdifferentiable (by simp) 0) hs0 u
  have r := mfderiv_comp_apply_of_eq (0:V) (hg.mdifferentiable (by simp) q)
    (h.smooth.mdifferentiable (by simp) 0) (cap_zero q B.b) u
  refine ⟨mfderiv (𝓡 2) (𝓡 2) B.site 0 u,?_⟩
  erw [germ.mfderiv_eq (I:=𝓡 2) (I':=𝓡 4),ContinuousLinearMap.comp_apply,r] at l
  exact l.symm.trans (congrArg (fun z : V => (show Euc 4 from mfderiv (𝓡 2) (𝓡 4) g q z)) hu)

theorem dual_regular (hj : Function.Injective j) (ej : Patch.Etale (n:=2) j)
    (hs : ContMDiff (𝓡 2) (𝓡 4) ∞ B.replace) (hg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (d : C(Round,W)) (hd : ContMDiff (𝓡 2) (𝓡 4) ∞ d) (t : Round)
    (tr : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (q,t)) :
    NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (B.replace ∘ Prod.fst) (d ∘ Prod.snd) (j 0,t) := by
  let J := (𝓡 2).prod (𝓡 2)
  intro w
  obtain ⟨v,e⟩ := tr w
  obtain ⟨u,h⟩ := B.cap_derivative hj ej hs hg v.1
  refine ⟨(u,v.2),?_⟩
  have gl := mfderiv_comp_apply (q,t) (I:=J) (f:=Prod.fst)
    (hg.mdifferentiable (by simp) q) mdifferentiableAt_fst v
  have gr := mfderiv_comp_apply (q,t) (I:=J) (f:=Prod.snd)
    (hd.mdifferentiable (by simp) t) mdifferentiableAt_snd v
  have fl := mfderiv_comp_apply (j 0,t) (I:=J) (f:=Prod.fst)
    (hs.mdifferentiable (by simp) (j 0)) mdifferentiableAt_fst (u,v.2)
  have fr := mfderiv_comp_apply (j 0,t) (I:=J) (f:=Prod.snd)
    (hd.mdifferentiable (by simp) t) mdifferentiableAt_snd (u,v.2)
  rw [mfderiv_fst] at gl fl
  rw [mfderiv_snd] at gr fr
  exact (congrArg₂ (fun a b : Euc 4 => a-b) (fl.trans (h.trans gl.symm))
    (fr.trans gr.symm)).trans e

end Strip
end SurfaceConcordance.Handle
