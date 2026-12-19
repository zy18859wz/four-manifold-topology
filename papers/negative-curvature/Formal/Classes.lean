module

public import Formal.Family
public import Formal.Curvature

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

/-- Levels lie in the appropriate group, and parameters are the actual time
coordinate. The normal subgroup method avoids any need to smooth a join. -/
structure TimePaths (P I : Type) [Group P] [Zero I] [One I] where
  regular : (I → P) → Prop
  const : ∀ a, regular (fun _ => a)
  mul : ∀ {u v}, regular u → regular v → regular (fun t => u t * v t)
  inv : ∀ {u}, regular u → regular (fun t => (u t)⁻¹)

namespace TimePaths
variable {P I : Type} [Group P] [Zero I] [One I] (s : TimePaths P I)

def component : Subgroup P where
  carrier := {a | ∃ u, u 0 = 1 ∧ u 1 = a ∧ s.regular u}
  one_mem' := ⟨_,rfl,rfl,s.const 1⟩
  mul_mem' := by
    rintro _ _ ⟨u,u₀,u₁,hu⟩ ⟨v,v₀,v₁,hv⟩
    exact ⟨_,by simp [u₀,v₀],by rw [u₁,v₁],s.mul hu hv⟩
  inv_mem' := by
    rintro _ ⟨u,u₀,u₁,hu⟩
    exact ⟨_,by simp [u₀],by rw [u₁],s.inv hu⟩

instance componentNormal : s.component.Normal where
  conj_mem := by
    rintro _ ⟨u,u₀,u₁,hu⟩ g
    exact ⟨_,by simp [u₀],by rw [u₁],s.mul (s.mul (s.const g) hu) (s.const g⁻¹)⟩

abbrev Classes := P ⧸ s.component
def quotient : P →* s.Classes := QuotientGroup.mk' s.component

theorem onto : Function.Surjective s.quotient := QuotientGroup.mk'_surjective _

theorem eq_iff {f g : P} :
    s.quotient f = s.quotient g ↔ ∃ h, h 0 = f ∧ h 1 = g ∧ s.regular h := by
  refine QuotientGroup.eq.trans ?_
  constructor
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨_,by simp [h₀],by simp [h₁],s.mul (s.const f) hc⟩
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨_,by simp [h₀],by rw [h₁],s.mul (s.const f⁻¹) hc⟩

def descend {K : Type} [Group K] (p : P →* K)
    (hp : ∀ h, s.regular h → p (h 0) = p (h 1)) : s.Classes →* K :=
  QuotientGroup.lift s.component p (by
    rintro _ ⟨h,h₀,h₁,hc⟩
    exact MonoidHom.mem_ker.mpr (by simpa only [h₀,h₁,map_one] using (hp h hc).symm))

end TimePaths

variable {M : Type} [TopologicalSpace M] (o : Orientation M)

abbrev Pos := ↥(positive o)
def topPaths : TimePaths (Pos o) unitInterval where
  regular h := Continuous (fun z : unitInterval × M => (h z.1).val z.2) ∧
    Continuous (fun z : unitInterval × M => (h z.1).val.symm z.2)
  const f := ⟨f.val.continuous.comp continuous_snd, f.val.symm.continuous.comp continuous_snd⟩
  mul := fun a b => ⟨a.1.comp (continuous_fst.prodMk b.1), b.2.comp (continuous_fst.prodMk a.2)⟩
  inv := fun a => ⟨a.2,a.1⟩

abbrev TopMCG := (topPaths o).Classes
abbrev qTop : Pos o →* TopMCG o := (topPaths o).quotient

local notation "J₄" => 𝓘(ℝ, Euc4)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) J₄)
variable [ChartedSpace Euc4 M]

def positiveSmooth : Subgroup (M ≃ₜ M) where
  carrier := {f | f ∈ positive o ∧ ContMDiff J₄ J₄ ∞ f ∧ ContMDiff J₄ J₄ ∞ f.symm}
  one_mem' := ⟨(positive o).one_mem,contMDiff_id,contMDiff_id⟩
  mul_mem' := by
    rintro f g ⟨hf,a,b⟩ ⟨hg,c,d⟩
    exact ⟨(positive o).mul_mem hf hg, a.comp c, d.comp b⟩
  inv_mem' := by
    rintro f ⟨hf,a,b⟩
    exact ⟨(positive o).inv_mem hf,b,a⟩

abbrev DiffPos := ↥(positiveSmooth o)
def includeSmooth : DiffPos o →* Pos o := Subgroup.inclusion (fun _ h => h.1)

/-- Smoothness at the ends is smoothness up to the closed time interval. -/
def cylinder (M : Type) : Set (ℝ × M) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ

def smPaths : TimePaths (DiffPos o) ℝ where
  regular h := ContMDiffOn JT J₄ ∞ (fun z : ℝ × M => (h z.1).val z.2) (cylinder M) ∧
    ContMDiffOn JT J₄ ∞ (fun z : ℝ × M => (h z.1).val.symm z.2) (cylinder M)
  const f := ⟨(f.property.2.1.comp contMDiff_snd).contMDiffOn,
    (f.property.2.2.comp contMDiff_snd).contMDiffOn⟩
  mul := fun a b =>
    ⟨a.1.comp (contMDiff_fst.contMDiffOn.prodMk b.1) (fun _ h => ⟨h.1, trivial⟩),
     b.2.comp (contMDiff_fst.contMDiffOn.prodMk a.2) (fun _ h => ⟨h.1, trivial⟩)⟩
  inv := fun a => ⟨a.2,a.1⟩

abbrev SmoothMCG := (smPaths o).Classes
abbrev qSm : DiffPos o →* SmoothMCG o := (smPaths o).quotient

def forgetMCG : SmoothMCG o →* TopMCG o :=
  (smPaths o).descend ((qTop o).comp (includeSmooth o)) (by
    intro h hh
    apply (topPaths o).eq_iff.mpr
    let k : unitInterval → Pos o := fun t => includeSmooth o (h t)
    have hc : Continuous (fun z : unitInterval × M => ((z.1 : ℝ),z.2)) := by fun_prop
    exact ⟨k,rfl,rfl,hh.1.continuousOn.comp_continuous hc (fun z => ⟨z.1.property,trivial⟩),
      hh.2.continuousOn.comp_continuous hc (fun z => ⟨z.1.property,trivial⟩)⟩)

/-- Actual diffeomorphism of the cylinder with the identity and f at its
ends. The ambient functions outside the cylinder carry no constraint. -/
structure CylinderDiff (f : M ≃ₜ M) (P Q : ℝ × M → ℝ × M) : Prop where
  maps : Set.MapsTo P (cylinder M) (cylinder M)
  inv_maps : Set.MapsTo Q (cylinder M) (cylinder M)
  left : Set.LeftInvOn Q P (cylinder M)
  right : Set.RightInvOn Q P (cylinder M)
  smooth : ContMDiffOn JT JT ∞ P (cylinder M)
  inv_smooth : ContMDiffOn JT JT ∞ Q (cylinder M)
  bot : ∀ x, P (0,x) = (0,x)
  top : ∀ x, P (1,x) = (1,f x)

def Pseudo (f : M ≃ₜ M) : Prop := ∃ P Q, CylinderDiff f P Q

end Niu
