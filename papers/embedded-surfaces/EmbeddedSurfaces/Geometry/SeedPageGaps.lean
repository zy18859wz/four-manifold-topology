import EmbeddedSurfaces.Geometry.SeedPageBoundary
import Mathlib.Topology.Instances.AddCircle.Real

/-! The actual free boundary arcs between consecutive paired intervals. Their
whole product with the vertical interval lies on the polynomial surface. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.PageGaps
open HeightBall ProductMarking
variable {g : ℕ}

abbrev Side (g : ℕ) := {q : Page g // ∀ t : unitInterval, ((actual g).symm (q,t)).val ∈ surface g}

/-- The vertical product on a subset of the actual boundary. -/
def vertical : C(Side g × unitInterval,surface g) where
  toFun x := ⟨((actual g).symm (x.1.val,x.2)).val,x.1.property x.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    ((actual g).symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))) _

theorem vertical_injective : Injective (vertical (g:=g)) := by
  intro x y h
  have e := congrArg Subtype.val h
  have k := (actual g).symm.injective (Subtype.ext e)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst k)) (congrArg (fun a : Page g × unitInterval => a.2) k)

private def value (k : ℕ) (t : ℝ) : ℝ :=
  (position k + 1) + t * ((position (k+1) : ℝ) - 1 - (position k + 1))

private theorem slope (k : ℕ) : (0:ℝ) < (position (k+1) : ℝ)-1-(position k+1) := by
  have h : (position k : ℝ)+10 ≤ position (k+1) := by exact_mod_cast position_gap (Nat.lt_succ_self k)
  linarith

private theorem val_bds (k : ℕ) (t : unitInterval) :
    (position k : ℝ)+1 ≤ value k t ∧ value k t ≤ (position (k+1):ℝ)-1 := by
  unfold value
  constructor
  · linarith [mul_nonneg t.property.1 (slope k).le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (slope k).le]

private theorem den_pos (g : ℕ) : 0 < 16*radius g := mul_pos (by norm_num) (radius_pos g)

private theorem gap_mem (k : ℕ) (hk : k+1 < 2*g) (t : unitInterval) :
    (value k t / (16*radius g), (1:ℝ)) ∈ Metric.closedBall (0:Plane) 1 := by
  have h : position (k+1) + 1 ≤ 48*(g+1) := by unfold position; omega
  have H : (position (k+1):ℝ)+1 ≤ 48*((g:ℝ)+1) := by exact_mod_cast h
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  refine ⟨?_,by norm_num⟩
  rw [Real.norm_eq_abs,abs_le,le_div_iff₀ (den_pos g),div_le_iff₀ (den_pos g)]
  have hi := val_bds k t
  unfold radius
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (position k), Nat.cast_nonneg (α:=ℝ) g]

def gap (g k : ℕ) (hk : k+1 < 2*g) : C(unitInterval,Square) where
  toFun t := ⟨_,gap_mem k hk t⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold value; fun_prop

theorem gap_injective (k : ℕ) (hk : k+1 < 2*g) : Injective (gap g k hk) := by
  intro t u e
  have h := congrArg (fun q : Square => q.val.1) e
  change value k t / _ = value k u / _ at h
  have he := (div_left_inj₀ (den_pos g).ne').mp h
  apply Subtype.ext
  unfold value at he
  exact (mul_left_inj' (slope k).ne').mp (add_left_cancel he)

theorem port_bounds (i : Fin g) (b : Bool) (t : unitInterval) :
    (position (slot i b):ℝ)-1 ≤ (port i b t).val.1 * (16*radius g) ∧
    (port i b t).val.1 * (16*radius g) ≤ (position (slot i b):ℝ)+1 := by
  cases b <;> change _ ≤ (_ / _)*_ ∧ (_ / _)*_ ≤ _
  all_goals rw [div_mul_cancel₀ _ (den_pos g).ne']
  · change _ ≤ (position (slot i false):ℝ)-1+2*t.val ∧ (position (slot i false):ℝ)-1+2*t.val ≤ _
    constructor <;> linarith [t.property.1,t.property.2]
  · change _ ≤ (position (slot i true):ℝ)-1+2*(1-t.val) ∧ (position (slot i true):ℝ)-1+2*(1-t.val) ≤ _
    constructor <;> linarith [t.property.1,t.property.2]

theorem gap_off (k : ℕ) (hk : k+1 < 2*g) (t : unitInterval) (ht : 0<t.val ∧ t.val<1)
    (i : Fin g) (b : Bool) (u : unitInterval) : gap g k hk t ≠ port i b u := by
  intro e
  have eqn := congrArg (fun q : Square => q.val.1 * (16*radius g)) e
  change value k t / _ * _ = _ at eqn
  rw [div_mul_cancel₀ _ (den_pos g).ne'] at eqn
  have hb := port_bounds i b u
  have low : (position k:ℝ)+1 < value k t := by
    unfold value; linarith [mul_pos ht.1 (slope k)]
  have high : value k t < (position (k+1):ℝ)-1 := by
    unfold value; nlinarith [mul_pos (sub_pos.mpr ht.2) (slope k)]
  by_cases h : slot i b ≤ k
  · have H : position (slot i b) ≤ position k := by
      rcases h.lt_or_eq with e|e
      · have := position_gap e; omega
      · rw [e]
    have H' : (position (slot i b):ℝ) ≤ position k := by exact_mod_cast H
    linarith
  · have H : position (k+1) ≤ position (slot i b) := by
      rcases (show k+1 ≤ slot i b by omega).lt_or_eq with e|e
      · have := position_gap e; omega
      · rw [e]
    have H' : (position (k+1):ℝ) ≤ position (slot i b) := by exact_mod_cast H
    linarith

theorem unit_dense : Dense {t : unitInterval | 0<t.val ∧ t.val<1} := by
  intro x
  rw [closure_subtype]
  have h : Subtype.val '' {t : unitInterval | 0<t.val ∧ t.val<1} = Ioo (0:ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hy; exact ⟨⟨z,hy.1.le,hy.2.le⟩,hy,rfl⟩
  rw [h,closure_Ioo (by norm_num : (0:ℝ)≠1)]
  exact x.property

theorem gap_boundary (k : ℕ) (hk : k+1 < 2*g) (t s : unitInterval) :
    ((actual g).symm (Quotient.mk _ (gap g k hk t),s)).val ∈ surface g := by
  let f (u : unitInterval) := level g ((actual g).symm (Quotient.mk _ (gap g k hk u),s)).val
  have cf : Continuous f := (level_smooth g).continuous.comp (continuous_subtype_val.comp
    ((actual g).symm.continuous.comp ((continuous_quotient_mk'.comp (gap g k hk).continuous).prodMk continuous_const)))
  apply (Set.EqOn.closure (s:={u : unitInterval | 0<u.val ∧ u.val<1}) (f:=f) (g:=fun _=>0) ?_ cf continuous_const) (unit_dense t)
  intro u hu
  apply PageBoundary.edge_mem g _ _ (gap_off k hk u hu) s
  exact le_antisymm (mem_closedBall_zero_iff.mp (gap g k hk u).property)
    (by change 1 ≤ max _ ‖(1:ℝ)‖; simp)

def sideGap (k : ℕ) (hk : k+1<2*g) : C(unitInterval,Side g) :=
  ⟨fun t => ⟨_,gap_boundary k hk t⟩,Continuous.subtype_mk
    (continuous_quotient_mk'.comp (gap g k hk).continuous) _⟩

def leftParam (b : Bool) : unitInterval := if b then 1 else 0
def rightParam (b : Bool) : unitInterval := leftParam (!b)

theorem gap_start (i : Fin g) (b : Bool) (h : slot i b+1<2*g) :
    gap g (slot i b) h 0 = port i b (rightParam b) := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  cases b <;> change value _ 0 / _ = (_ - 1 + 2 * _) / _
  · change value _ 0 / _ = ((position (slot i false):ℝ)-1+2*1) / _
    simp [value]; ring
  · change value _ 0 / _ = ((position (slot i true):ℝ)-1+2*(1-0)) / _
    simp [value]; ring

theorem gap_end (k : ℕ) (h : k+1<2*g) (j : Fin g) (c : Bool) (hj : k+1=slot j c) :
    gap g k h 1 = port j c (leftParam c) := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  cases c
  · change value k 1 / _ = ((position (slot j false):ℝ)-1+2*0)/_
    simp [value,hj]
  · change value k 1 / _ = ((position (slot j true):ℝ)-1+2*(1-1))/_
    simp [value,hj]

/-- The extra last handle has adjacent banks in odd genus. Its intervening
gap closes to a simple boundary loop under the actual disk identification. -/
def lastDisk (r : ℕ) : Fin (2*r+1) := ⟨2*r,by omega⟩

theorem last_slots (r : ℕ) :
    slot (lastDisk r) false = 4*r ∧ slot (lastDisk r) true = 4*r+1 := by
  simp [slot,lastDisk]

private theorem last_lt (r : ℕ) : slot (lastDisk r) false + 1 < 2*(2*r+1) := by
  rw [(last_slots r).1]; omega

def oddGap (r : ℕ) := sideGap (g:=2*r+1) (slot (lastDisk r) false) (last_lt r)

theorem odd_closes (r : ℕ) : oddGap r 0 = oddGap r 1 := by
  apply Subtype.ext
  change Quotient.mk _ (gap _ _ _ 0) = Quotient.mk _ (gap _ _ _ 1)
  rw [gap_start,gap_end _ _ (lastDisk r) true (by rw [(last_slots r).1,(last_slots r).2])]
  exact Quotient.sound (Or.inr ⟨lastDisk r,false,1,rfl,rfl⟩)

theorem gap_simple (k : ℕ) (hk : k+1<2*g) (s t : unitInterval) (st : sideGap k hk s = sideGap k hk t) :
    s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  have h := Quotient.exact (congrArg Subtype.val st)
  change (pairing g).r (gap g k hk s) (gap g k hk t) at h
  rcases h with e|⟨i,b,u,es,et⟩
  · exact Or.inl (gap_injective k hk e)
  · have endpt (v : unitInterval) (c : Bool) (eqn : gap g k hk v = port i c u) : v=0 ∨ v=1 := by
      by_contra! hv
      exact gap_off k hk v ⟨lt_of_le_of_ne v.property.1 (fun h => hv.1 (Subtype.ext h.symm)),
        lt_of_le_of_ne v.property.2 (fun h => hv.2 (Subtype.ext h))⟩ i c u eqn
    rcases endpt s b es with rfl|rfl <;> rcases endpt t (!b) et with rfl|rfl <;> simp

/-- Descend a parametrized loop with only its endpoints identified to an
injectively parametrized additive circle. -/
def circleOf {X : Type*} [TopologicalSpace X] (f : C(unitInterval,X)) (h : f 0 = f 1) :
    C(AddCircle (1:ℝ),X) where
  toFun := AddCircle.liftIco 1 0 (IccExtend (by norm_num : (0:ℝ)≤1) f)
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · simpa using h
    · exact (continuous_IccExtend_iff.mpr f.continuous).continuousOn

theorem circleOf_at {X : Type*} [TopologicalSpace X] (f : C(unitInterval,X)) (h : f 0=f 1)
    (u : unitInterval) (hu : u.val<1) : circleOf f h (u.val : AddCircle (1:ℝ)) = f u := by
  change AddCircle.liftIco (1:ℝ) 0 (IccExtend (by norm_num : (0:ℝ)≤1) f) (u.val : AddCircle (1:ℝ))=f u
  rw [AddCircle.liftIco_zero_coe_apply (show u.val ∈ Ico (0:ℝ) 1 from ⟨u.property.1,hu⟩)]
  simp

theorem circleOf_injective {X : Type*} [TopologicalSpace X] (f : C(unitInterval,X)) (h : f 0=f 1)
    (inj : ∀ s t : unitInterval, s.val<1 → t.val<1 → f s=f t → s=t) : Injective (circleOf f h) := by
  intro a b eqn
  let u := AddCircle.equivIco (1:ℝ) 0 a
  let v := AddCircle.equivIco (1:ℝ) 0 b
  have hu : u.val<1 := by simpa using u.property.2
  have hv : v.val<1 := by simpa using v.property.2
  let s : unitInterval := ⟨u.val,u.property.1,hu.le⟩
  let t : unitInterval := ⟨v.val,v.property.1,hv.le⟩
  have ea : (s.val : AddCircle (1:ℝ))=a := AddCircle.coe_equivIco
  have eb : (t.val : AddCircle (1:ℝ))=b := AddCircle.coe_equivIco
  rw [← ea,← eb,circleOf_at _ _ s hu,circleOf_at _ _ t hv] at eqn
  rw [← ea,← eb,inj s t hu hv eqn]

def oddCircle (r : ℕ) : C(AddCircle (1:ℝ),Side (2*r+1)) := circleOf _ (odd_closes r)

theorem odd_injective (r : ℕ) : Injective (oddCircle r) := by
  apply circleOf_injective
  intro s t hs ht eqn
  rcases gap_simple _ (last_lt r) s t eqn with e|⟨h,e⟩|⟨e,h⟩
  · exact e
  · subst t; norm_num at ht
  · subst s; norm_num at hs

def oddAnnulus (r : ℕ) : C(AddCircle (1:ℝ) × unitInterval, surface (2*r+1)) :=
  vertical.comp ((oddCircle r).prodMap (.id _))

theorem oddAnnulus_injective (r : ℕ) : Injective (oddAnnulus r) := by
  intro x y h
  have e := vertical_injective h
  exact Prod.ext (odd_injective r (congrArg Prod.fst e)) (congrArg (fun a : Side (2*r+1) × unitInterval => a.2) e)

theorem oddAnnulus_embedded (r : ℕ) : IsEmbedding (oddAnnulus r) :=
  ((oddAnnulus r).continuous.isClosedEmbedding (oddAnnulus_injective r)).isEmbedding

end EmbeddedSurfaces.Geometry.Seed.PageGaps
#print axioms EmbeddedSurfaces.Geometry.Seed.PageGaps.gap_boundary
#print axioms EmbeddedSurfaces.Geometry.Seed.PageGaps.oddAnnulus_embedded
