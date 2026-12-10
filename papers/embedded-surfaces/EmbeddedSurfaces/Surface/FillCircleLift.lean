import EmbeddedSurfaces.Surface.LabelTwist
import Mathlib.Analysis.Convex.Contractible

/-! The two directions of a homeomorphism of a based marked circle,
using its unique real lift through the specified lift of the basepoint. -/
noncomputable section
open Function Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Labels.MarkedCircle
abbrev C₁ := AddCircle (1 : ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem lift (f : C₁≃ₜC₁) (zero : f 0=0) :
    ∃ L : C(ℝ,ℝ), L 0=0 ∧ ∀ x, ((L x:ℝ):C₁)=f (x:C₁) := by
  let F : C(ℝ,C₁) := ⟨fun x => f (x:C₁),f.continuous.comp (AddCircle.continuous_mk' _)⟩
  obtain ⟨L,⟨base,chain⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts F 0 0 (by simpa [F] using zero.symm)
  exact ⟨L,base,congrFun chain⟩

private theorem lift_comp {f : C₁≃ₜC₁} {L K : C(ℝ,ℝ)}
    (L0 : L 0=0) (K0 : K 0=0)
    (liftsL : ∀ x, ((L x:ℝ):C₁)=f (x:C₁)) (liftsK : ∀ x, ((K x:ℝ):C₁)=f.symm (x:C₁)) :
    ∀ x, K (L x)=x := by
  apply congrFun
  apply (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq (K.continuous.comp L.continuous) continuous_id _ 0
  · simpa [L0] using K0
  · funext x; exact ((liftsK _).trans (congrArg f.symm (liftsL x))).trans (f.symm_apply_apply _)

/-- A based circle homeomorphism lifts to a real homeomorphism fixing zero. -/
theorem lift_homeomorph (f : C₁≃ₜC₁) (zero : f 0=0) :
    ∃ L : ℝ≃ₜℝ, L 0=0 ∧ ∀ x, ((L x:ℝ):C₁)=f (x:C₁) := by
  obtain ⟨u,hu,eu⟩:=lift f zero
  obtain ⟨v,hv,ev⟩:=lift f.symm (f.symm_apply_eq.mpr zero.symm)
  exact ⟨{ toFun:=u,invFun:=v,left_inv:=lift_comp hu hv eu ev,
           right_inv:=lift_comp (f:=f.symm) hv hu ev eu,
           continuous_toFun:=u.continuous,continuous_invFun:=v.continuous },hu,eu⟩

private theorem integer_iff (x : ℝ) : (x:C₁)=0 ↔ ∃ n : ℤ, x=n := by
  constructor
  · intro e
    obtain ⟨n,hn⟩:=QuotientAddGroup.eq_iff_sub_mem.mp (show (x:C₁)=((0:ℝ):C₁) by simpa using e)
    change n • (1:ℝ)=x-0 at hn
    exact ⟨n,by simpa using hn.symm⟩
  · rintro ⟨n,rfl⟩; simp

private theorem one_of_mono {f : C₁≃ₜC₁} (L : ℝ≃ₜℝ) (z : L 0=0)
    (lifts : ∀ x, ((L x:ℝ):C₁)=f (x:C₁)) (mono : StrictMono L) : L 1=1 := by
  have fixed : f 0=0 := by simpa [z] using (lifts 0).symm
  have Z (x : ℝ) : (∃ n : ℤ, L x=n) ↔ ∃ n : ℤ, x=n := by
    rw [←integer_iff,←integer_iff,lifts]
    simpa only [fixed] using (f.injective.eq_iff (a := (x:C₁)) (b := 0))
  obtain ⟨n,hn⟩:=(Z 1).mpr ⟨1,by simp⟩
  obtain ⟨m,hm⟩:=(Z (L.symm 1)).mp ⟨1,by simp⟩
  have np : (0:ℝ)<n := by rw [←hn,←z]; exact mono zero_lt_one
  have mp : (0:ℝ)<m := by
    rw [←hm,←mono.lt_iff_lt,z,L.apply_symm_apply]; exact zero_lt_one
  have m1 : (1:ℝ)≤m := by exact_mod_cast (show (1:ℤ)≤m by exact_mod_cast mp)
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by exact_mod_cast np)
  exact le_antisymm (by have h:=mono.monotone m1; rw [←hm,L.apply_symm_apply] at h; exact h) (hn ▸ n1)

def reversal : C₁≃ₜC₁ := Homeomorph.neg C₁

def direction (b : Bool) : C₁≃ₜC₁ := if b then reversal else Homeomorph.refl _

theorem normalized (f : C₁≃ₜC₁) (zero : f 0=0) :
    ∃ (b : Bool) (L : ℝ≃ₜℝ), StrictMono L ∧ L 0=0 ∧ L 1=1 ∧
      ∀ x, ((L x:ℝ):C₁)=direction b (f (x:C₁)) := by
  obtain ⟨L,hz,hL⟩:=lift_homeomorph f zero
  rcases L.continuous.strictMono_of_inj L.injective with inc|dec
  · exact ⟨false,L,inc,hz,one_of_mono L hz hL inc,hL⟩
  · let K:=L.trans (Homeomorph.neg ℝ)
    have hK (x : ℝ) : ((K x:ℝ):C₁)=reversal (f (x:C₁)) := by
      change ((-L x:ℝ):C₁)= -f (x:C₁); rw [AddCircle.coe_neg,hL]
    have inc : StrictMono K := fun _ _ lt => neg_lt_neg (dec lt)
    have k0 : K 0=0 := by change -L 0=0; simp [hz]
    exact ⟨true,K,inc,k0,one_of_mono (f:=f.trans reversal) K k0 hK inc,hK⟩

end EmbeddedSurfaces.Geometry.Labels.MarkedCircle
#print axioms EmbeddedSurfaces.Geometry.Labels.MarkedCircle.normalized
