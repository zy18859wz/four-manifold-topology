import SurfaceConcordance.SevenTubeSphere
import SurfaceConcordance.SevenTubeInput

/-! The actual replacement on the original parametrized surface. -/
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

def site (x : V) : S := j (B.a • x)

theorem site_inj (hj : Function.Injective j) : Function.Injective B.site :=
  hj.comp (smul_right_injective _ B.pos.ne')

theorem site_etale (ej : Patch.Etale (n:=2) j) : Patch.Etale (n:=2) B.site := by
  have a : ContDiff ℝ ∞ (fun x : V => B.a • x) := by fun_prop
  have a' : ContDiff ℝ ∞ (fun x : V => B.a⁻¹ • x) := by fun_prop
  refine ⟨ej.smooth.comp a.contMDiff,?_⟩
  intro x
  obtain ⟨r,h,e,rj,jr⟩ := ej.inverse (B.a • x)
  refine ⟨fun y => B.a⁻¹ • r y,a'.contMDiff.contMDiffAt.comp _ h,?_,?_,?_⟩
  · change B.a⁻¹ • r (j (B.a • x)) = x
    rw [e,inv_smul_smul₀ B.pos.ne']
  · filter_upwards [rj] with y hy
    change j (B.a • B.a⁻¹ • r y) = y
    rw [smul_inv_smul₀ B.pos.ne']
    exact hy
  · filter_upwards [(a.continuous.continuousAt (x:=x)).eventually jr] with y hy
    change B.a⁻¹ • r (j (B.a • y)) = y
    rw [show r (j (B.a • y)) = B.a • y from hy,inv_smul_smul₀ B.pos.ne']

def model (x : V) : W :=
  if ‖x‖ ≤ 1 then g (cap q B.b x)
  else if 2 ≤ ‖x‖ then f (B.site x)
  else B.P (neck x)

theorem model_cap {x : V} (h : ‖x‖ ≤ 1) : B.model x = g (cap q B.b x) := if_pos h

theorem model_outer {x : V} (h : 2 ≤ ‖x‖) : B.model x = f (B.site x) := by
  rw [model,if_neg (by linarith),if_pos h]

theorem neck_cap {x : V} (hx : x ≠ 0) (hb : neck x ∈ block) (h : ht x = 1) :
    B.P (neck x) = g (cap q B.b x) := by
  rw [neck_in h] at hb ⊢
  rw [B.top _ hb.1,cap_overlap q B.pos' hx]
  rfl

theorem neck_outer {x : V} (hb : neck x ∈ block) (h : ht x = 0) :
    B.P (neck x) = f (B.site x) := by
  rw [neck_out h] at hb ⊢
  exact B.bottom _ hb.1

theorem model_neck {x : V} (h : 1/2 ≤ ‖x‖) (k : ‖x‖ ≤ 3) : B.model x = B.P (neck x) := by
  by_cases i : ‖x‖ ≤ 1
  · rw [B.model_cap i,B.neck_cap (norm_pos_iff.mp (by linarith)) (neck_block h k) (ht_inner i)]
  by_cases o : 2 ≤ ‖x‖
  · rw [B.model_outer o,B.neck_outer (neck_block h k) (ht_outer o)]
  rw [model,if_neg i,if_neg o]

def replace (y : S) : W := if h : y ∈ range B.site then B.model h.choose else f y

theorem replace_site (hj : Function.Injective j) (x : V) : B.replace (B.site x) = B.model x := by
  have hx := mem_range_self (f:=B.site) x
  rw [replace,dif_pos hx,B.site_inj hj hx.choose_spec]

theorem replace_off {y : S} (hy : y ∉ range B.site) : B.replace y = f y := dif_neg hy

theorem replace_center (hj : Function.Injective j) : B.replace (j 0) = g q := by
  rw [← show B.site 0 = j 0 from by simp [site],B.replace_site hj,
    B.model_cap (by simp),cap_zero]

theorem replace_changed {y : S} (hy : B.replace y ≠ f y) :
    ∃ x : V,B.site x = y ∧ ‖x‖ ≤ 2 ∧ B.replace y = B.model x := by
  by_cases h : y ∈ range B.site
  · refine ⟨h.choose,h.choose_spec,?_,dif_pos h⟩
    by_contra! k
    exact hy (by rw [replace,dif_pos h,B.model_outer k.le,h.choose_spec])
  exact (hy (B.replace_off h)).elim

theorem confined {y : S} (hy : B.replace y ≠ f y) :
    f y ∈ U ∧ B.replace y ∈ U ∪ range g := by
  obtain ⟨x,rfl,k,eq⟩ := B.replace_changed hy
  have h3 : ‖x‖ ≤ 3 := by linarith
  have left := B.inside (show (x,0,0) ∈ block from ⟨h3,by norm_num,by norm_num⟩)
  rw [B.bottom _ h3] at left
  refine ⟨left,?_⟩
  by_cases i : ‖x‖ ≤ 1
  · rw [eq,B.model_cap i]; exact Or.inr (mem_range_self _)
  have h : 1/2 ≤ ‖x‖ := by linarith
  rw [eq,B.model_neck h h3]
  exact Or.inl (B.inside (neck_block h h3))

theorem hits_old (dis : Disjoint (range f) (range g)) {y : S}
    (hy : B.replace y ∈ range f) : B.replace y = f y := by
  by_contra h
  obtain ⟨x,rfl,k,eq⟩ := B.replace_changed h
  by_cases i : ‖x‖ ≤ 1
  · rw [eq,B.model_cap i] at hy
    exact Set.disjoint_left.mp dis hy (mem_range_self _)
  have a : 1/2 ≤ ‖x‖ := by linarith
  have b : ‖x‖ ≤ 3 := by linarith
  rw [eq,B.model_neck a b] at hy h
  exact h (B.neck_outer (neck_block a b) (B.hits_bot _ (neck_block a b) hy).1)

theorem hits_sphere (dis : Disjoint (range f) (range g)) {y : S}
    (hy : B.replace y ∈ range g) :
    ∃ x : V,B.site x = y ∧ B.replace y = g (cap q B.b x) := by
  have h : B.replace y ≠ f y := fun e => Set.disjoint_left.mp dis (e.symm ▸ mem_range_self y) hy
  obtain ⟨x,rfl,k,eq⟩ := B.replace_changed h
  refine ⟨x,rfl,?_⟩
  by_cases i : ‖x‖ ≤ 1
  · rw [eq,B.model_cap i]
  have a : 1/2 ≤ ‖x‖ := by linarith
  have b : ‖x‖ ≤ 3 := by linarith
  rw [eq,B.model_neck a b] at hy ⊢
  exact B.neck_cap (norm_pos_iff.mp (by linarith)) (neck_block a b)
    (B.hits_top _ (neck_block a b) hy).1

theorem in_neck {y : S} (hf : B.replace y ∉ range f) (hg : B.replace y ∉ range g) :
    ∃ x : V,B.site x = y ∧ x ≠ 0 ∧ neck x ∈ block ∧ B.replace y = B.P (neck x) := by
  obtain ⟨x,rfl,k,eq⟩ := B.replace_changed (fun e => hf ⟨y,e.symm⟩)
  have i : ¬ ‖x‖ ≤ 1 := by
    intro h
    rw [eq,B.model_cap h] at hg
    exact hg (mem_range_self _)
  have a : 1/2 ≤ ‖x‖ := by linarith
  have b : ‖x‖ ≤ 3 := by linarith
  exact ⟨x,rfl,norm_pos_iff.mp (by linarith),neck_block a b,eq.trans (B.model_neck a b)⟩

theorem replace_inj (ef : Function.Injective f) (eg : Function.Injective g)
    (dis : Disjoint (range f) (range g)) : Function.Injective B.replace := by
  intro x y eq
  by_cases h : B.replace x ∈ range f
  · exact ef ((B.hits_old dis h).symm.trans (eq.trans (B.hits_old dis (eq ▸ h))))
  by_cases k : B.replace x ∈ range g
  · obtain ⟨u,eu,hu⟩ := B.hits_sphere dis k
    obtain ⟨v,ev,hv⟩ := B.hits_sphere dis (y:=y) (eq ▸ k)
    rw [hu,hv] at eq
    exact eu.symm.trans ((congrArg B.site (cap_injective q B.pos' (eg eq))).trans ev)
  obtain ⟨u,eu,nu,bu,hu⟩ := B.in_neck h k
  obtain ⟨v,ev,nv,bv,hv⟩ := B.in_neck (y:=y) (eq ▸ h) (eq ▸ k)
  rw [hu,hv] at eq
  exact eu.symm.trans ((congrArg B.site (neck_injective nu nv (B.inj bu bv eq))).trans ev)

end Strip
end SurfaceConcordance.Handle
