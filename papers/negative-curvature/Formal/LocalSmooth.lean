module

public import Formal.SmoothPath
public import Formal.LocalTop

@[expose] public section
noncomputable section
open ContDiff Set Topology

namespace Niu

/-- The smooth relative group on V in product covering coordinates, using
representatives identical on a full side collar. -/
def RelSm : Subgroup (↥Rel) where
  carrier := { f | StripSmooth (preferred f) }
  one_mem' := by change StripSmooth _; rw [map_one]; exact StripSmooth.one
  mul_mem' := by
    intro f g hf hg
    change StripSmooth _
    rw [map_mul]
    exact StripSmooth.mul hf hg
  inv_mem' := by
    intro f hf
    change StripSmooth _
    rw [map_inv]
    exact StripSmooth.symm hf

abbrev RS := ↥RelSm

def localChart : RS →* (Strip ≃ₜ Strip) := preferred.comp RelSm.subtype

abbrev SmJoint (h : ℝ → RS) : Prop := SmoothPath (fun t => localChart (h t))

theorem SmJoint.const (f : RS) : SmJoint (fun _ => f) := SmoothPath.const f.property

theorem SmJoint.mul {h k : ℝ → RS} (hf : SmJoint h) (hg : SmJoint k) :
    SmJoint (fun t => h t * k t) := by
  simp only [SmJoint,map_mul]
  exact SmoothPath.mul hf hg

theorem SmJoint.inv {h : ℝ → RS} (hf : SmJoint h) : SmJoint (fun t => (h t)⁻¹) := by
  simp only [SmJoint,map_inv,Homeomorph.inv_def]
  exact SmoothPath.symm hf

def RelSm0 : Subgroup RS where
  carrier := { f | ∃ h : ℝ → RS, h 0 = 1 ∧ h 1 = f ∧ SmJoint h }
  one_mem' := ⟨fun _ => 1,rfl,rfl,SmJoint.const _⟩
  mul_mem' := by
    rintro f g ⟨h,h₀,h₁,hc⟩ ⟨k,k₀,k₁,kc⟩
    exact ⟨_,by simp only [h₀,k₀,one_mul],by rw [h₁,k₁],SmJoint.mul hc kc⟩
  inv_mem' := by
    rintro f ⟨h,h₀,h₁,hc⟩
    exact ⟨_,by simp only [h₀,inv_one],by rw [h₁],SmJoint.inv hc⟩

instance relSm0Normal : RelSm0.Normal where
  conj_mem := by
    rintro f ⟨h,h₀,h₁,hc⟩ g
    exact ⟨_,by simp [h₀],by rw [h₁],SmJoint.mul (SmJoint.mul (SmJoint.const g) hc)
      (SmJoint.const g⁻¹)⟩

abbrev DSS := RS ⧸ RelSm0

def qD : RS →* DSS := QuotientGroup.mk' RelSm0

theorem qD_surjective : Function.Surjective qD := QuotientGroup.mk'_surjective RelSm0

theorem qD_eq_iff {f g : RS} : qD f = qD g ↔
    ∃ h : ℝ → RS, h 0 = f ∧ h 1 = g ∧ SmoothPath (fun t => preferred (h t).val) := by
  refine QuotientGroup.eq.trans ?_
  constructor
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨fun t => f * h t,by simp [h₀],by simp [h₁],SmJoint.mul (SmJoint.const f) hc⟩
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨fun t => f⁻¹ * h t,by simp [h₀],by simp only [h₁],SmJoint.mul (SmJoint.const f⁻¹)
      (show SmJoint h from hc)⟩

def descendD {G : Type*} [Group G] (F : RS →* G)
    (h : ∀ p : ℝ → RS, SmoothPath (fun t => preferred (p t).val) → F (p 0) = F (p 1)) :
    DSS →* G :=
  QuotientGroup.lift RelSm0 F (by
    rintro f ⟨p,h₀,h₁,hc⟩
    exact MonoidHom.mem_ker.mpr (by simpa only [h₀,h₁,map_one] using (h p hc).symm))

theorem joint_of_preferred {p : ℝ → ↥Rel}
    (h : ContinuousOn (fun q : ℝ × Strip => preferred (p q.1) q.2) (Icc 0 1 ×ˢ univ)) :
    Continuous (fun q : unitInterval × V => (p q.1.val).val q.2) := by
  have hid : IsOpenMap (id : unitInterval → _) := by intro s hs; simpa using hs
  have hquot : IsQuotientMap (Prod.map (id : unitInterval → _) proj) :=
    (hid.prodMap isOpenMap_proj).isQuotientMap
      (continuous_id.prodMap continuous_proj) (Function.surjective_id.prodMap proj_surjective)
  rw [hquot.continuous_iff]
  let g := fun q : unitInterval × W => liftW (p q.1.val) q.2
  have he : Continuous (fun q : unitInterval × W => inc (g q)) := by
    have hh := h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_inc.comp continuous_snd) : Continuous (fun q : unitInterval × W =>
        (q.1.val, inc q.2))) (fun q => ⟨q.1.property, mem_univ _⟩)
    simpa only [Function.comp_def,preferred_inc,g] using hh
  have hg : Continuous g := he.fst.prodMk (he.snd.subtype_mk _)
  have hh : Continuous (fun q : unitInterval × W => (p q.1.val).val (proj q.2)) := by
    simpa only [Function.comp_def,g,proj_liftW] using continuous_proj.comp hg
  exact hh

theorem SmJoint.top {h : ℝ → RS} (hc : SmJoint h) :
    RelJoint (fun t => (h t.val).val) :=
  ⟨joint_of_preferred (p := fun t => (h t).val) hc.sm.continuousOn,
    joint_of_preferred (p := fun t => ((h t)⁻¹).val) (SmJoint.inv hc).sm.continuousOn⟩

def forgetD : DSS →* B := descendD (qB.comp RelSm.subtype) (by
  intro h hh
  exact qB_eq_iff.mpr ⟨fun t => (h t.val).val, rfl, rfl, SmJoint.top (h := h) hh⟩)

@[simp] theorem forgetD_qD (f : RS) : forgetD (qD f) = qB f.val := rfl

end Niu
