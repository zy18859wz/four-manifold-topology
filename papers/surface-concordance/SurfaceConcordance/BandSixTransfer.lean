import SurfaceConcordance.BandSixMotion

/-! Transfer a neat band and its based representative along a diffeomorphism
preserving the embedded surface and homotopic to the identity rel basepoint. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

open CategoryTheory
variable {b : Cylinder → N} {f : C(S,N)} {s : S}
    {t : FundamentalGroup N (f s)}

theorem transport_loop {u : N → N} (x : N)
    (H : I × N → N) (ch : Continuous H)
    (start : ∀ p, H (0,p) = p) (stop : ∀ p, H (1,p) = u p)
    (fixed : ∀ r, H (r,x) = x)
    {y z : N} {p q : Path x y} {v w : Path x z}
    (pv : ∀ r, u (p r) = v r) (qw : ∀ r, u (q r) = w r) :
    basedLoop p q = basedLoop v w := by
  have hp : ∀ r, u ((p.trans q.symm) r) = (v.trans w.symm) r :=
    trans_proj (⟨u,by
      have eq : u = fun p => H (1,p) := funext (fun p => (stop p).symm)
      rw [eq]
      exact ch.comp (continuous_const.prodMk continuous_id)⟩ : C(N,N))
      pv (fun r => qw _)
  let l := p.trans q.symm
  have rel : l.Homotopic (v.trans w.symm) := by
    refine ⟨⟨⟨⟨fun r => H (r.1,l r.2),ch.comp
      (continuous_fst.prodMk (l.continuous.comp continuous_snd))⟩,fun r => start _,
        fun r => (stop _).trans (hp r)⟩,?_⟩⟩
    intro r i hi
    change H (r,l i) = l i
    rcases hi with h | h
    · rw [show i = 0 from h,l.source,fixed]
    · rw [show i = 1 from h,l.target,fixed]
  apply End.ext
  change FundamentalGroupoid.fromPath ⟦p⟧ ≫ inv (FundamentalGroupoid.fromPath ⟦q⟧) =
    FundamentalGroupoid.fromPath ⟦v⟧ ≫ inv (FundamentalGroupoid.fromPath ⟦w⟧)
  rw [← Groupoid.inv_eq_inv,← Groupoid.inv_eq_inv]
  exact (show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk (v.trans w.symm)
    from Quotient.sound rel)

theorem transport_core {u : N → N} (cu : Continuous u) (ef : IsEmbedding f)
    (preserve : ∀ p, u p ∈ range f ↔ p ∈ range f)
    (H : I × N → N) (ch : Continuous H)
    (start : ∀ p, H (0,p) = p) (stop : ∀ p, H (1,p) = u p)
    (fixed : ∀ r, H (r,f s) = f s) (core : basedCore b f s t) :
    basedCore (u ∘ b) f s t := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  choose g hg using fun x => (preserve (f x)).mpr (mem_range_self x)
  have eq : f ∘ g = u ∘ f := funext hg
  have cg : Continuous g := ef.continuous_iff.mpr (eq.symm ▸ cu.comp f.continuous)
  have fs : u (f s) = f s := (stop _).symm.trans (fixed 1)
  have gs : g s = s := ef.injective ((hg s).trans fs)
  let η' : Path s (g z) := (η.map cg).cast gs.symm rfl
  let R : Path (f (g z)) (u (b (0,0))) := (r.map cu).cast (hg z) rfl
  let D : Path (u (b (0,0))) (u (b (0,0))) := c.map cu
  refine ⟨g z,η',R,D,fun _ => congrArg u (hr _),fun _ => congrArg u (hc _),?_⟩
  let j := ((Path.refl (f s)).trans (η.map f.continuous)).trans r
  let k := ((Path.refl (f s)).trans (η'.map f.continuous)).trans R
  let U : C(N,N) := ⟨u,cu⟩
  have pk : ∀ r, U (j r) = k r :=
    trans_proj U (l:=r) (n:=R) (trans_proj U (fun _ => fs) (fun _ => (hg _).symm)) (fun _ => rfl)
  exact transport_loop (u:=u) (f s) H ch start stop fixed (p:=j.trans c) (q:=j)
    (v:=k.trans D) (w:=k) (trans_proj U pk (fun _ => rfl)) pk

variable [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]

theorem transport_band (d : Diffeomorph (𝓡 3) (𝓡 3) N N ∞)
    (T : Set N) (preserve : ∀ p, d p ∈ T ↔ p ∈ T) (orig : NeatBand b T) :
    NeatBand (d ∘ b) T := by
  refine ⟨d.continuous.comp_continuousOn orig.cont,
    fun x hx y hy => d.injective.eq_iff.trans (orig.fib x hx y hy),
    fun x hx => (preserve _).trans (orig.seam x hx),?_⟩
  intro x hx
  obtain ⟨g,ge,gs,gi,tr⟩ := orig.immersion x hx
  refine ⟨d ∘ g,ge.fun_comp d,gs.mono (fun _ hy => d.contMDiffAt.comp _ hy),?_,?_⟩
  · rw [mfderiv_comp _ (d.contMDiff.mdifferentiable (by simp) _)
      (gs.self_of_nhds.mdifferentiableAt (by simp))]
    have h : Function.Injective (mfderiv (𝓡 3) (𝓡 3) d (g x)) :=
      ((IsImmersion.id (I:=𝓡 3)).comp_diffeomorph d).mfderiv_injective (by simp) _
    exact h.comp gi
  intro bd
  obtain ⟨a,sa,cut,side,rank⟩ := tr bd
  have cont : Tendsto d.symm (𝓝 ((d ∘ g) x)) (𝓝 (g x)) := by
    simpa [ContinuousAt] using (d.symm.continuous.continuousAt (x:=d (g x)))
  refine ⟨a ∘ d.symm, (cont.eventually sa).mono (fun _ hy => hy.comp _ d.symm.contMDiffAt),?_,?_,?_⟩
  · filter_upwards [cont.eventually cut] with y hy
    simpa only [Function.comp_apply,d.apply_symm_apply] using (preserve (d.symm y)).trans hy
  · simpa only [Function.comp_apply,d.symm_apply_apply] using side
  · simpa only [Function.comp_def,d.symm_apply_apply] using rank

end SurfaceConcordance.GraphBuild.Separation

