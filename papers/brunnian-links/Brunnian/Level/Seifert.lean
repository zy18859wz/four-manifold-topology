module

public import Brunnian.Level.Connected

/-!
# A Seifert manifold from a regular preimage of a ray

First take the oriented zero level of the imaginary part. On this
manifold, the real part is regular over zero by the tangent kernel
property. Its nonpositive sublevel is compact. Select the connected
part containing the specified boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

attribute [local instance] LevelModel.topology LevelModel.hausdorff LevelModel.countable
  LevelModel.charts LevelModel.manifold

variable {n : ℕ} {F : S (n+2) → ℂ}

theorem regular_re (P : LevelModel n (fun x => (F x).im))
    (hs : ContMDiff (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ F) (p : P.M)
    (h : Surjective (mvfderiv (𝓡 (n+2)) F (P.incl p))) :
    Surjective (mvfderiv (𝓡 (n+1)) (fun x => (F (P.incl x)).re) p) := by
  intro r
  obtain ⟨v,hv⟩ := h ⟨r,0⟩
  have hi : mvfderiv (𝓡 (n+2)) (fun x => (F x).im) (P.incl p) v = 0 :=
    (linear_part Complex.imCLM (hs _) v).trans (congrArg Complex.im hv)
  obtain ⟨w,hw⟩ := P.tangent p v hi
  refine ⟨w,?_⟩
  change mvfderiv (𝓡 (n+1)) ((fun x => (F x).re) ∘ P.incl) p w = r
  rw [mvfderiv_comp_apply p (((smooth_re hs) _).mdifferentiableAt (by simp))
    ((P.embedded.contMDiff p).mdifferentiableAt (by simp)),hw]
  exact (linear_part Complex.reCLM (hs _) v).trans (congrArg Complex.re hv)

theorem regular_shift {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {f : M → ℝ} (h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (x : M)
    (hr : Surjective (mvfderiv (𝓡 n) f x)) :
    Surjective (mvfderiv (𝓡 n) (fun p => f p + 1) x) := by
  rw [mvfderiv_fun_add ((h x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero]
  exact hr

theorem seifert_of_level_exact (level : OrientedRegularLevel) (ht : ∀ x, TransverseAt F x)
    (hr : ∀ x, F x = 0 → Surjective (mvfderiv (𝓡 (n+2)) F x))
    (hb : IsConnected {x | F x = 0}) :
    ∃ V : Seifert n, V.boundary = {x | F x = 0} ∧
      V.carrier ⊆ {x | (F x).im = 0 ∧ (F x).re ≤ 0} ∧
      ∀ x, F x = 0 → ∀ᶠ y in 𝓝 x, y ∈ V.carrier ↔ (F y).im = 0 ∧ (F y).re ≤ 0 := by
  have hs : ContMDiff (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ F := fun x => (ht x).1
  obtain ⟨P⟩ := level (fun x => (F x).im) (smooth_im hs) (fun x => (ht x).2)
  have he := P.embedded.isEmbedding
  let _ : CompactSpace P.M := by
    refine ⟨?_⟩
    rw [he.isCompact_iff, image_univ, P.image]
    exact (isClosed_eq (smooth_im hs).continuous continuous_const).isCompact
  let f (p : P.M) := (F (P.incl p)).re
  have hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f := (smooth_re hs).comp P.embedded.contMDiff
  have hi (p : P.M) : (F (P.incl p)).im = 0 := P.image.le ⟨p,rfl⟩
  have zero (p : P.M) : f p + 1 = 1 ↔ F (P.incl p) = 0 := by
    rw [add_eq_right]
    exact ⟨fun h => Complex.ext h (hi p),fun h => congrArg Complex.re h⟩
  have image : P.incl '' {p | f p + 1 = 1} = {x | F x = 0} := by
    ext x
    constructor
    · rintro ⟨p,h,rfl⟩
      exact (zero p).mp h
    intro h
    obtain ⟨p,rfl⟩ := P.image.ge (show (F x).im = 0 from congrArg Complex.im h)
    exact ⟨p,(zero p).mpr h,rfl⟩
  have conn : IsConnected {p | f p + 1 = 1} := by
    rw [← image] at hb
    exact ⟨image_nonempty.mp hb.nonempty, he.isInducing.isPreconnected_image.mp hb.2⟩
  have reg (p : P.M) (hp : f p + 1 = 1) :=
    regular_shift hf p (regular_re P hs p (hr _ ((zero p).mp hp)))
  obtain ⟨g,hg,r,c,k,sub,eq,germ⟩ := select_sublevel_exact (hf.add contMDiff_const) conn reg
  let V : Seifert n :=
    { M := P.M
      orientable := P.orientable
      f := P.incl
      embedded := P.embedded
      height := g
      smooth := hg
      regular := r
      compact := c
      connected := k }
  have hsub : V.carrier ⊆ {x | (F x).im = 0 ∧ (F x).re ≤ 0} := by
    rintro x ⟨p,hp,rfl⟩
    have h : f p + 1 ≤ 1 := sub hp
    exact ⟨hi p, le_of_add_le_add_right (h.trans_eq (zero_add 1).symm)⟩
  refine ⟨V,?_,hsub,?_⟩
  · change P.incl '' {p | g p = 1} = _
    rw [eq]
    exact image
  intro x hx
  obtain ⟨p,rfl⟩ := P.image.ge (show (F x).im = 0 from congrArg Complex.im hx)
  have hlocal : {q | g q = f q + 1} ∈ 𝓝 p := germ p ((zero p).mpr hx)
  rw [he.isInducing.nhds_eq_comap] at hlocal
  filter_upwards [Filter.mem_comap'.mp hlocal] with y hy
  refine ⟨fun h => hsub h,fun h => ?_⟩
  obtain ⟨q,rfl⟩ := P.image.ge h.1
  have eqg : g q = f q + 1 := hy (x := q) rfl
  refine ⟨q,?_,rfl⟩
  change g q ≤ 1
  rw [eqg]
  exact (add_le_add_left (show f q ≤ 0 from h.2) 1).trans_eq (zero_add _)

theorem seifert_of_level (level : OrientedRegularLevel) (ht : ∀ x, TransverseAt F x)
    (hr : ∀ x, F x = 0 → Surjective (mvfderiv (𝓡 (n+2)) F x))
    (hb : IsConnected {x | F x = 0}) :
    ∃ V : Seifert n, V.boundary = {x | F x = 0} ∧
      V.carrier ⊆ {x | (F x).im = 0 ∧ (F x).re ≤ 0} := by
  obtain ⟨V,hb,hc,_⟩ := seifert_of_level_exact level ht hr hb
  exact ⟨V,hb,hc⟩

end Brunnian.Level
