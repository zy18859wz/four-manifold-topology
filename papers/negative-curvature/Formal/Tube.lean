module

public import Mathlib

@[expose] public section
noncomputable section

namespace Niu

abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
abbrev Strip := ℝ × Euc3
abbrev Disk := ↥(Metric.closedBall (0 : Euc3) 1)
abbrev W := ℝ × Disk
abbrev Circle1 := AddCircle (1:ℝ)
abbrev V := Circle1 × Disk
def inc : W → Strip := fun w => (w.1,w.2.val)
def proj : W → V := fun w => (w.1,w.2)
def bdry : Set V := {v | ‖v.2.val‖ = 1}

def Rel : Subgroup (V ≃ₜ V) where
  carrier := {f | ∀ v ∈ bdry, f v = v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg v hv
    change f (g v) = v
    rw [hg v hv, hf v hv]
  inv_mem' := by
    intro f hf v hv
    exact f.symm_apply_eq.mpr (hf v hv).symm

open Topology

theorem covering_prod_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : X → Y} (hp : IsCoveringMap p) :
    IsCoveringMap (fun w : X × Z => (p w.1,w.2)) := by
  intro y
  let I := ↥(p ⁻¹' {y.1})
  obtain ⟨hd,U,hU,ho,hpU,H,hH⟩ := hp y.1
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  let E := (Set.univ : Set Z)
  have he : IsOpen E := isOpen_univ
  refine ⟨hd, U ×ˢ E, ⟨hU,Set.mem_univ _⟩, ho.prod he, hpU.prod he, ?_⟩
  let G := (Homeomorph.Set.prod (p ⁻¹' U) E).trans
    ((H.prodCongr (Homeomorph.refl E)).trans
    ((Homeomorph.prodAssoc U I E).trans
    (((Homeomorph.refl U).prodCongr (Homeomorph.prodComm I E)).trans
    ((Homeomorph.prodAssoc U E I).symm.trans
    ((Homeomorph.Set.prod U E).symm.prodCongr (Homeomorph.refl I))))))
  refine ⟨G, fun x => Prod.ext ?_ rfl⟩
  exact hH ⟨x.val.1,x.property.1⟩

theorem isCoveringMap_proj : IsCoveringMap proj :=
  covering_prod_right (AddCircle.isCoveringMap_coe (1 : ℝ))

@[fun_prop] theorem continuous_proj : Continuous proj := isCoveringMap_proj.continuous
theorem isOpenMap_proj : IsOpenMap proj := isCoveringMap_proj.isOpenMap
theorem proj_surjective : Function.Surjective proj := by
  rintro ⟨x,y⟩
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(t,y),Prod.ext ht rfl⟩
theorem isQuotientMap_proj : IsQuotientMap proj :=
  isCoveringMap_proj.isQuotientMap proj_surjective

theorem proj_eq_iff (z w : W) : proj z = proj w ↔ ∃ n : ℤ, z = (w.1 + n, w.2) := by
  have eq (x y : ℝ) : (x : Circle1) = (y : Circle1) ↔ ∃ n : ℤ, x = y + n := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul,mul_one]
    exact exists_congr fun _ => by constructor <;> intro h <;> linarith
  rcases z with ⟨x,u⟩
  rcases w with ⟨y,v⟩
  simp only [proj, Prod.mk.injEq, eq]
  constructor
  · rintro ⟨⟨n,h⟩,hu⟩
    exact ⟨n,h,hu⟩
  · rintro ⟨n,h,hu⟩
    exact ⟨⟨n,h⟩,hu⟩

@[fun_prop] theorem continuous_inc : Continuous inc := by unfold inc; fun_prop

theorem inc_injective : Function.Injective inc := by
  intro x y h
  exact Prod.ext (congrArg (fun p : Strip => p.1) h) (Subtype.ext (congrArg (fun p : Strip => p.2) h))

theorem disk_le (v : Disk) : ‖v.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using v.property

theorem rel_boundary (f : ↥Rel) (v : V) (h : ‖v.2.val‖ = 1) : f.val v = v :=
  f.property v h

instance diskContractible : ContractibleSpace Disk :=
  (convex_closedBall (0 : Euc3) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩

instance diskLocallyPathConnected : LocallyPathConnectedSpace Disk :=
  Convex.locallyPathConnectedSpace Euc3 (convex_closedBall (0 : Euc3) 1)

/-- Parameterized relative homeomorphisms with joint continuity in both directions. -/
def RelJoint (h : unitInterval → ↥Rel) : Prop :=
  Continuous (fun p : unitInterval × V => (h p.1).val p.2) ∧
  Continuous (fun p : unitInterval × V => (h p.1).val.symm p.2)

theorem RelJoint.const (f : ↥Rel) : RelJoint (fun _ => f) :=
  ⟨f.val.continuous.comp continuous_snd, f.val.symm.continuous.comp continuous_snd⟩

theorem RelJoint.mul {h k : unitInterval → ↥Rel} (a : RelJoint h) (b : RelJoint k) :
    RelJoint (fun t => h t * k t) :=
  ⟨a.1.comp (continuous_fst.prodMk b.1), b.2.comp (continuous_fst.prodMk a.2)⟩

theorem RelJoint.inv {h : unitInterval → ↥Rel} (a : RelJoint h) :
    RelJoint (fun t => (h t)⁻¹) := ⟨a.2,a.1⟩

/-- Relative homeomorphisms isotopic to the identity. -/
def Rel0 : Subgroup ↥Rel where
  carrier := { f | ∃ h : unitInterval → ↥Rel, h 0 = 1 ∧ h 1 = f ∧ RelJoint h }
  one_mem' := ⟨fun _ => 1,rfl,rfl,RelJoint.const _⟩
  mul_mem' := by
    rintro f g ⟨h,h₀,h₁,hc⟩ ⟨k,k₀,k₁,kc⟩
    exact ⟨_,by simp only [h₀,k₀,one_mul],by rw [h₁,k₁],hc.mul kc⟩
  inv_mem' := by
    rintro f ⟨h,h₀,h₁,hc⟩
    exact ⟨_,by simp only [h₀,inv_one],by rw [h₁],hc.inv⟩

instance rel0Normal : Rel0.Normal where
  conj_mem := by
    rintro f ⟨h,h₀,h₁,hc⟩ g
    exact ⟨_,by simp [h₀],by rw [h₁],((RelJoint.const g).mul hc).mul (RelJoint.const g⁻¹)⟩

/-- The full topological mapping class group of the product tube relative to its boundary. -/
abbrev B := ↥Rel ⧸ Rel0

def qB : ↥Rel →* B := QuotientGroup.mk' Rel0

theorem qB_surjective : Function.Surjective qB := QuotientGroup.mk'_surjective Rel0

theorem qB_eq_iff {f g : ↥Rel} : qB f = qB g ↔
    ∃ h : unitInterval → ↥Rel, h 0 = f ∧ h 1 = g ∧
      Continuous (fun p : unitInterval × V => (h p.1).val p.2) ∧
      Continuous (fun p : unitInterval × V => (h p.1).val.symm p.2) := by
  refine QuotientGroup.eq.trans ?_
  constructor
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨fun t => f * h t,by simp [h₀],by simp [h₁],(RelJoint.const f).mul hc⟩
  · rintro ⟨h,h₀,h₁,hc⟩
    exact ⟨fun t => f⁻¹ * h t,by simp [h₀],by simp only [h₁],(RelJoint.const f⁻¹).mul hc⟩

def descendB {G : Type*} [Group G] (F : ↥Rel →* G)
    (h : ∀ p : unitInterval → ↥Rel, RelJoint p → F (p 0) = F (p 1)) : B →* G :=
  QuotientGroup.lift Rel0 F (by
    rintro f ⟨p,h₀,h₁,hc⟩
    exact MonoidHom.mem_ker.mpr (by simpa only [h₀,h₁,map_one] using (h p hc).symm))

end Niu
