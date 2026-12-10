import EmbeddedSurfaces.Surface.LabelPolygon
import EmbeddedSurfaces.Surface.FillOrdered

/-! An ambient homeomorphism compactly supported in the explicit disk face
is isotopic to the identity. The isotopy and its inverse fix the complement
of a single compact subdisk throughout. -/
noncomputable section
open Set Function Topology Filter
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Labels.Face
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E ≃ₜ E)

private def shrink (t : ℝ) (x : E) : E := x+t • (f (t⁻¹ • x) - t⁻¹ • x)

private theorem shrink_eq {t : ℝ} (ht : t≠0) (x : E) :
    shrink f t x=t • f (t⁻¹ • x) := by
  simp [shrink,smul_sub,smul_smul,ht]

omit [NormedSpace ℝ E] in
private theorem outside_symm {R : ℝ} (h : ∀ x, R<‖x‖ → f x=x) :
    ∀ x, R<‖x‖ → f.symm x=x := by
  intro x hx; exact f.symm_apply_eq.mpr (h x hx).symm

private theorem shrink_cont {R : ℝ} (h : ∀ x, R<‖x‖ → f x=x) :
    Continuous (fun p : ℝ×E => shrink f p.1 p.2) := by
  have bound (x : E) : ‖f x-x‖ ≤ 2 * max 0 R := by
    by_cases hx : R<‖x‖
    · simp [h x hx]
    · have hf : ‖f x‖ ≤ R := by
        by_contra! hn
        have e := (outside_symm f h) (f x) hn
        rw [f.symm_apply_apply] at e
        exact hx (e.symm ▸ hn)
      exact (norm_sub_le ..).trans (by linarith [le_of_not_gt hx,le_max_right 0 R])
  rw [continuous_iff_continuousAt]; intro p
  apply continuousAt_snd.add
  by_cases ht : p.1=0
  · change Tendsto _ (𝓝 p) (𝓝 (p.1 • _))
    rw [ht,zero_smul]
    apply squeeze_zero_norm (a:=fun q : ℝ×E => |q.1| * (2*max 0 R))
    · intro q; rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
    · have hc : Continuous (fun q : ℝ×E => |q.1| * (2*max 0 R)) := by fun_prop
      have lim : Tendsto (fun q : ℝ×E => |q.1| * (2*max 0 R)) (𝓝 p) (𝓝 (|p.1| * (2*max 0 R))) := hc.continuousAt
      simpa only [ht,abs_zero,zero_mul] using lim
  · apply continuousAt_fst.smul
    have hi := (continuousAt_fst (X:=ℝ) (Y:=E) (p:=p)).inv₀ ht |>.smul continuousAt_snd
    exact (f.continuous.continuousAt.comp hi).sub hi

private theorem shrink_out {R : ℝ} (h : ∀ x, R<‖x‖ → f x=x) (t : I) (x : E)
    (hx : R<‖x‖) : shrink f t x=x := by
  by_cases ht : (t:ℝ)=0
  · simp [shrink,ht]
  have hi : R<‖(t:ℝ)⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg t.property.1]
    have hp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hp).mpr t.property.2))
  simp [shrink,h _ hi]

private theorem shrink_inv (t : I) (x : E) :
    shrink f.symm t (shrink f t x)=x := by
  by_cases ht : (t:ℝ)=0
  · simp [shrink,ht]
  rw [shrink_eq _ ht,shrink_eq _ ht,smul_smul,inv_mul_cancel₀ ht,one_smul,
    f.symm_apply_apply,smul_smul,mul_inv_cancel₀ ht,one_smul]

variable {X : Type} [TopologicalSpace X] [T2Space X] {U : Set X} (e : U ≃ₜ E)

private def patch (t : I) (x : X) := open Classical in
  if hx : x∈U then (e.symm (shrink f t (e ⟨x,hx⟩))).val else x

omit [T2Space X] in
private theorem patch_in (t : I) (x : U) :
    patch f e t x.val=(e.symm (shrink f t (e x))).val := by simp [patch,x.property]

omit [T2Space X] in
omit [T2Space X] in
private theorem patch_inv (t : I) (x : X) : patch f.symm e t (patch f e t x)=x := by
  by_cases h : x∈U
  · let v : U := ⟨x,h⟩
    change patch f.symm e t (patch f e t v.val)=v.val
    rw [patch_in,patch_in,e.apply_symm_apply,shrink_inv,e.symm_apply_apply]
  · simp [patch,h]

private theorem patch_cont [ProperSpace E] (hU : IsOpen U) {R : ℝ} (h : ∀ x, R<‖x‖ → f x=x) :
    Continuous (fun q : I×X => patch f e q.1 q.2) := by
  let B := (fun x : E => (e.symm x).val) '' Metric.closedBall 0 R
  have closed : IsClosed B := ((isCompact_closedBall (0:E) R).image (continuous_subtype_val.comp e.symm.continuous)).isClosed
  rw [continuous_iff_continuousAt]; rintro ⟨t,x⟩
  by_cases hx : x∈U
  · let v : U := ⟨x,hx⟩
    have emb : IsOpenEmbedding (Prod.map id (Subtype.val : U→X) : I×U→I×X) :=
      IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal
    apply (emb.continuousAt_iff (x:=(t,v))).mp
    have hc := continuous_subtype_val.comp (e.symm.continuous.comp ((shrink_cont f h).comp
      ((continuous_subtype_val.comp (continuous_fst (X:=I) (Y:=U))).prodMk (e.continuous.comp continuous_snd))))
    change ContinuousAt (fun q : I×U => patch f e q.1 q.2.val) (t,v)
    simp_rw [patch_in]
    exact hc.continuousAt
  · have hb : x∉B := by rintro ⟨y,_,rfl⟩; exact hx (e.symm y).property
    apply continuousAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (closed.isOpen_compl.mem_nhds hb)] with q hq
    by_cases hy : q.2∈U
    · let v : U := ⟨q.2,hy⟩
      have ho : R<‖e v‖ := by
        by_contra! hn
        exact hq ⟨e v,by simpa [Metric.mem_closedBall,dist_zero_right] using hn,congrArg Subtype.val (e.symm_apply_apply v)⟩
      change patch f e q.1 v.val=v.val
      rw [patch_in,shrink_out f h _ _ ho,e.symm_apply_apply]
    · simp [patch,hy]

/-- Alexander isotopy through global ambient homeomorphisms, applied to
a single disk chart of an oriented closed surface. -/
theorem compact_support {S : ClosedOriented 2} {V : Set S.carrier} (openV : IsOpen V)
    (chart : V ≃ₜ E) [ProperSpace E] (a : positive S) {K : Set S.carrier}
    (compact : IsCompact K) (inside : K⊆V) (fixed : ∀ x∉K, a.val x=x) :
    (QuotientGroup.mk a : MappingClass S)=1 := by
  classical
  have keep (x : S.carrier) : x∈V ↔ a.val x∈V := by
    constructor
    · intro hx
      by_contra bad
      have eqn := a.val.injective (fixed (a.val x) (mt (@inside _) bad))
      exact bad (eqn.symm ▸ hx)
    · intro hx
      by_contra bad
      rw [fixed x (mt (@inside _) bad)] at hx
      exact bad hx
  let aV := a.val.subtype keep
  let f := chart.symm.trans (aV.trans chart)
  have kc : IsCompact ((Subtype.val : V→S.carrier) ⁻¹' K) :=
    IsInducing.subtypeVal.isCompact_preimage' compact (by simpa using inside)
  obtain ⟨R,hr⟩ := (kc.image chart.continuous).isBounded.subset_closedBall (0:E)
  have bound (y : E) (hy : R<‖y‖) : f y=y := by
    let x:=chart.symm y
    have nk : x.val∉K := by
      intro hh
      have hx := hr (mem_image_of_mem chart (show x∈(Subtype.val : V→S.carrier) ⁻¹' K from hh))
      rw [show chart x=y from chart.apply_symm_apply y] at hx
      exact hy.not_ge (by simpa using hx)
    change chart (aV x)=y
    rw [show aV x=x from Subtype.ext (fixed x.val nk)]
    exact chart.apply_symm_apply y
  have hc:=patch_cont f chart openV bound
  have hi:=patch_cont f.symm chart openV (outside_symm f bound)
  let H (t : I) : S.carrier ≃ₜ S.carrier :=
    { toFun := patch f chart t
      invFun := patch f.symm chart t
      left_inv := patch_inv f chart t
      right_inv := patch_inv f.symm chart t
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hi.comp (continuous_const.prodMk continuous_id) }
  let A : Family (⊤ : Subgroup (S.carrier≃ₜS.carrier)) :=
    { atTime t := ⟨H t,Subgroup.mem_top _⟩
      forward := hc
      backward := hi }
  have start : (A.atTime 0).val=1 := by
    ext x
    change patch f chart 0 x=x
    by_cases h : x∈V <;> simp [patch,h,shrink]
  have finish : (A.atTime 1).val=a.val := by
    ext x
    change patch f chart 1 x=a.val x
    by_cases h : x∈V
    · let v : V:=⟨x,h⟩
      change patch f chart 1 v.val=a.val v.val
      rw [patch_in]
      change (chart.symm (shrink f 1 (chart v))).val=_
      rw [shrink_eq f one_ne_zero,inv_one,one_smul,one_smul]
      change (chart.symm (chart (aV (chart.symm (chart v))))).val=_
      simp only [chart.symm_apply_apply]; rfl
    · simp [patch,h,fixed x (mt (@inside _) h)]
  let P : Family (positive S) :=
    { atTime t:=⟨_,preserves_slice A start t⟩
      forward:=A.forward
      backward:=A.backward }
  exact (QuotientGroup.eq_one_iff a).mpr ⟨P,Subtype.ext start,Subtype.ext finish⟩

end EmbeddedSurfaces.Geometry.Labels.Face

namespace EmbeddedSurfaces.Geometry.Seed.FillChain
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

/-- Fixing a neighborhood of the whole filling graph kills the actual mapping
class. The complementary cut cell is the one obtained from the polynomial model. -/
theorem trivial_of_graph_neighborhood (hg : 0<g) (a : positive Σ₀) (N : Set (surface g))
    (openN : IsOpen N) (graph : (complement g)ᶜ ⊆ N) (fixed : ∀ x∈N, a.val x=x) :
    (QuotientGroup.mk a : MappingClass Σ₀)=1 := by
  have openFace : IsOpen (complement g) :=
    (isClosed_iUnion_of_finite (fun k => (embedded (g:=g) k).isClosed_range)).isOpen_compl
  apply Labels.Face.compact_support (S:=Σ₀) openFace (complementPlane hg) a openN.isClosed_compl.isCompact
  · exact compl_subset_comm.mp graph
  · intro x hx
    exact fixed x (not_not.mp hx)

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Labels.Face.compact_support
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.trivial_of_graph_neighborhood
