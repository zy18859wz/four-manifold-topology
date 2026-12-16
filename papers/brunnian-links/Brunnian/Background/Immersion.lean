module

public import Brunnian.Geometry.Smooth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Injective immersions of compact curves

One scalar coordinate with nonzero derivative gives a smooth local inverse.
Compactness separates a smaller arc from the rest of the image.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology Filter
open scoped ContDiff

namespace Curve

theorem inverse {S : Set ℝ} {p : ℝ → ℝ} (ho : IsOpen S) (hz : 0 ∈ S)
    (hp : ContDiffOn ℝ ∞ p S) (hn : deriv p 0 ≠ 0) :
    ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ T ⊆ S ∧ IsOpen (p '' T) ∧
      ∃ q : ℝ → ℝ, LeftInvOn q p T ∧ MapsTo q (p '' T) S ∧ ContDiffOn ℝ ∞ q (p '' T) := by
  have h := hp.contDiffAt (ho.mem_nhds hz)
  have hd := h.hasStrictDerivAt (h.differentiableAt (by simp)).hasDerivAt (by simp)
  have df := hd.hasStrictFDerivAt_equiv hn
  let d := df.toOpenPartialHomeomorph p
  let T := d.source ∩ (S ∩ (deriv p) ⁻¹' {0}ᶜ)
  have hc : ContinuousOn (deriv p) S :=
    (hp.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply (continuousOn_const (c := (1:ℝ)))
  have ht : IsOpen T := d.open_source.inter (hc.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl)
  have he : IsOpen (p '' T) := d.isOpen_image_of_subset_source ht inter_subset_left
  refine ⟨T,ht,⟨df.mem_toOpenPartialHomeomorph_source,hz,hn⟩,fun _ h' => h'.2.1,he,
    d.symm,fun _ ht' => d.left_inv ht'.1,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    change d.symm (d y) ∈ S
    exact (d.left_inv hy.1).symm ▸ hy.2.1
  · rintro _ ⟨y,hy,rfl⟩
    have hy' := hp.contDiffAt (ho.mem_nhds hy.2.1)
    have eq : d.symm (p y) = y := d.left_inv hy.1
    have h₀ : deriv p y ≠ 0 := hy.2.2
    have hd' : HasDerivAt p (deriv p y) y := (hy'.differentiableAt (by simp)).hasDerivAt
    exact (d.contDiffAt_symm_deriv h₀ (show p y ∈ d.target from d.map_source hy.1)
      (by rw [eq]; exact hd') (by rw [eq]; exact hy')).contDiffWithinAt

/-- Smooth coordinates about a point of a curve. Only the local parametrization
and the neighborhood property of its images will be used. -/
structure ArcAt (A : Region) (x : V) (c : ℝ → V) : Prop where
  zero : c 0 = x
  smooth : ∃ S : Set ℝ, IsOpen S ∧ 0 ∈ S ∧ ContDiffOn ℝ ∞ c S ∧ MapsTo c S A
  neighborhood : ∀ T : Set ℝ, IsOpen T → 0 ∈ T →
    ∃ W : Region, IsOpen W ∧ x ∈ W ∧ A ∩ W ⊆ c '' T

def RegularAt (A : Region) (f : V → V) (x : V) : Prop :=
  ∃ (c : ℝ → V) (j : Fin 10), ArcAt A x c ∧ deriv (fun t => f (c t) j) 0 ≠ 0

theorem embedded {A Y : Region} {f : V → V} (hc : IsCompact A) (hm : MapsTo f A Y)
    (hf : SmoothOn f A) (hi : InjOn f A) (hr : ∀ x ∈ A, RegularAt A f x) : IsEmb f A Y := by
  refine ⟨hm,hf,invFunOn f A,hi.leftInvOn_invFunOn,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,j,a,hn⟩ := hr _ hx
  obtain ⟨S,hs,hz,hc',mc⟩ := a.smooth
  obtain ⟨U,hu,hxU,g,hg,e⟩ := hf x hx
  let P := S ∩ c ⁻¹' U
  have op : IsOpen P := hc'.continuousOn.isOpen_inter_preimage hs hu
  have zp : 0 ∈ P := ⟨hz,show c 0 ∈ U by rwa [a.zero]⟩
  let p := fun t => f (c t) j
  have hp : ContDiffOn ℝ ∞ p P := by
    refine (contDiffOn_pi.mp (hg.comp_inter hc') j).congr ?_
    exact fun _ ht => congrFun (e ⟨mc ht.1,ht.2⟩) j
  obtain ⟨T,ht,zt,tp,ot,q,l,mq,hq⟩ := inverse op zp hp hn
  obtain ⟨W,hw,hxW,sub⟩ := a.neighborhood T ht zt
  have clo := ((hc.diff hw).image_of_continuousOn (hf.continuousOn.mono sdiff_subset)).isClosed
  let R := (fun z : V => z j) ⁻¹' (p '' T)
  have or' : IsOpen R := ot.preimage (continuous_apply j)
  have er : f x ∈ R := ⟨0,zt,by change f (c 0) j = f x j; rw [a.zero]⟩
  have ec : f x ∉ f '' (A \ W) := by
    rintro ⟨y,hy,ey⟩
    exact hy.2 ((hi hy.1 hx ey).symm ▸ hxW)
  have hq' : ContDiffOn ℝ ∞ (c ∘ q) (p '' T) :=
    hc'.comp hq (fun _ hy => (mq hy).1)
  refine ⟨R ∩ (f '' (A \ W))ᶜ,or'.inter clo.isOpen_compl,⟨er,ec⟩,
    (c ∘ q) ∘ (fun z : V => z j),hq'.comp (by fun_prop) (fun _ hy => hy.1),?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,_,hny⟩
  have hyW : y ∈ W := by
    by_contra h
    exact hny ⟨y,⟨hy,h⟩,rfl⟩
  rw [hi.leftInvOn_invFunOn hy]
  obtain ⟨t,ht',rfl⟩ := sub ⟨hy,hyW⟩
  exact congrArg c (l ht').symm

end Curve
end Brunnian
