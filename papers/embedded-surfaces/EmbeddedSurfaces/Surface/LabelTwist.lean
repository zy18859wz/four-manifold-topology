import EmbeddedSurfaces.Geometry.Statements
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle

/-! The annular correction used when regluing a boundary-setwise isotopy:
interpolate a periodic lifted displacement linearly across the collar. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels.Collar
open Set Topology Function
open scoped unitInterval
abbrev C₁ := AddCircle (1 : ℝ)
abbrev Annulus := C₁ × I
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable (d : C(I × C₁,ℝ))

/-- Lift of the interpolated angular coordinate on the universal cover. -/
def angularLift (t r : I) (x : ℝ) : ℝ := x + (1-r.val)*d (t,(x:C₁))

private theorem castInt (n : ℤ) : ((n:ℝ):C₁) = 0 := by
  simp

private theorem shift (t r : I) (x : ℝ) (n : ℤ) :
    angularLift d t r (x+n) = angularLift d t r x + n := by
  simp only [angularLift,AddCircle.coe_add,castInt,add_zero]
  ring

private theorem increasing (h : ∀ t, StrictMono (fun x : ℝ => x + d (t,(x:C₁)))) (t r : I) :
    StrictMono (angularLift d t r) := by
  intro x y hxy
  have hf := h t hxy
  have a := r.property.1
  have b := r.property.2
  change x+(1-(r:ℝ))*d (t,(x:C₁)) < y+(1-(r:ℝ))*d (t,(y:C₁))
  by_cases h₁ : (r:ℝ)=1
  · simpa [h₁] using hxy
  · have h₂ := mul_lt_mul_of_pos_left hf (sub_pos.mpr (lt_of_le_of_ne b h₁))
    nlinarith [mul_nonneg a (sub_nonneg.mpr hxy.le)]

private theorem covers (t r : I) : Surjective (angularLift d t r) := by
  intro y
  let f := angularLift d t r
  let n : ℤ := ⌊y-f 0⌋
  have hc : Continuous f := by
    change Continuous (fun x : ℝ => x + (1-r.val)*d (t,(x:C₁)))
    fun_prop
  have lo : f n ≤ y := by
    simpa [f] using (show angularLift d t r n ≤ y from by
      have a := shift d t r 0 n
      rw [zero_add] at a
      rw [a]
      have b := Int.floor_le (y-f 0)
      change (n:ℝ) ≤ y-f 0 at b
      linarith)
  have hi : y ≤ f ((n:ℝ)+1) := by
    have a := shift d t r (n:ℝ) 1
    have b := shift d t r 0 n
    simp only [Int.cast_one,zero_add] at a b
    have c := Int.lt_floor_add_one (y-f 0)
    change y-f 0 < (n:ℝ)+1 at c
    change y ≤ angularLift d t r ((n:ℝ)+1)
    rw [a,b]; linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (n:ℝ) ≤ n+1 by linarith) hc.continuousOn ⟨lo,hi⟩
  exact ⟨x,hx⟩

/-- This collar map equals the boundary displacement at radius zero and
is fixed pointwise at radius one. -/
def correction (t : I) (z : Annulus) : Annulus :=
  (z.1 + (((1-z.2.val)*d (t,z.1):ℝ):C₁),z.2)

private theorem correction_mk (t r : I) (x : ℝ) :
    correction d t ((x:C₁),r) = ((angularLift d t r x : C₁),r) := by
  simp [correction,angularLift]

private theorem fiber_bijective (h : ∀ t, StrictMono (fun x : ℝ => x + d (t,(x:C₁)))) (t : I) :
    Bijective (correction d t) := by
  constructor
  · rintro ⟨x,r⟩ ⟨y,s⟩ eqn
    have hrs : r = s := congrArg Prod.snd eqn
    subst s
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [correction_mk,correction_mk] at eqn
    have eqang := congrArg Prod.fst eqn
    obtain ⟨n,hn⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eqang
    change n • (1:ℝ) = angularLift d t r a - angularLift d t r b at hn
    simp only [zsmul_eq_mul,mul_one] at hn
    have ab : a=b+n := (increasing d h t r).injective (by rw [shift]; linarith)
    simp [ab]
  · rintro ⟨z,r⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨x,hx⟩ := covers d t r y
    exact ⟨((x:C₁),r),by simpa [correction_mk] using congrArg (fun u : ℝ => ((u:C₁),r)) hx⟩

/-- The homeomorphism on time times the whole annulus includes joint
continuity of the inverses in time and radius. -/
def track (h : ∀ t, StrictMono (fun x : ℝ => x + d (t,(x:C₁)))) :
    (I × Annulus) ≃ₜ (I × Annulus) := by
  let e : I × Annulus ≃ I × Annulus := Equiv.prodShear (Equiv.refl _) (fun t =>
    Equiv.ofBijective (correction d t) (fiber_bijective d h t))
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  change Continuous (fun u : I × Annulus => (u.1,correction d u.1 u.2))
  unfold correction
  fun_prop

@[simp] theorem track_apply (h) (t : I) (z : Annulus) : track d h (t,z) = (t,correction d t z) := rfl

theorem boundaries (t : I) (z : C₁) :
    correction d t (z,0) = (z + ((d (t,z):ℝ):C₁),0) ∧ correction d t (z,1)=(z,1) := by
  simp [correction]

theorem endpoints (n : ℤ) (start : ∀ z, d (0,z)=0) (finish : ∀ z, d (1,z)=n) (z : Annulus) :
    correction d 0 z = z ∧ correction d 1 z = (z.1 + ((-(n:ℝ)*z.2.val:ℝ):C₁), z.2) := by
  rcases z with ⟨z,r⟩
  have e : (1-r.val)*(n:ℝ) = (-(n:ℝ)*r.val)+n := by ring
  simp [correction,start,finish,e]

/-- The real-valued displacement of a family of lifted boundary maps.
Equivariance under integer translations lets it descend continuously in both variables. -/
private def representative (z : C₁) : ℝ := (QuotientAddGroup.mk_surjective z).choose

private theorem representative_coe (z : C₁) : ((representative z:ℝ):C₁) = z :=
  (QuotientAddGroup.mk_surjective z).choose_spec

private def value (q : C(I × ℝ,ℝ)) (a : I × C₁) : ℝ :=
  q (a.1,representative a.2)-representative a.2

private theorem value_coe (q : C(I × ℝ,ℝ))
    (period : ∀ t x (n : ℤ), q (t,x+n) = q (t,x)+n) (t : I) (x : ℝ) :
    value q (t,(x:C₁)) = q (t,x)-x := by
  obtain ⟨n,hn⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (representative_coe (x:C₁))
  change n • (1:ℝ) = representative (x:C₁)-x at hn
  simp only [zsmul_eq_mul,mul_one] at hn
  have hx : representative (x:C₁)=x+n := by linarith
  unfold value
  dsimp only
  rw [hx,period]
  ring

def displacement (q : C(I × ℝ,ℝ))
    (period : ∀ t x (n : ℤ), q (t,x+n) = q (t,x)+n) : C(I × C₁,ℝ) where
  toFun := value q
  continuous_toFun := by
    let F : I × ℝ → I × C₁ := Prod.map id (fun y : ℝ => (y:C₁))
    have hF : IsOpenQuotientMap F := IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hF.continuous_comp_iff.mp
    have eqn : value q ∘ F = (fun a => q a - a.2) := funext fun a => value_coe q period a.1 a.2
    rw [eqn]; fun_prop

/-- The lifted mismatch of the two boundary parametrizations is corrected by
an actual annular isotopy from the identity to the signed integer twist. -/
theorem regluing (q : C(I × ℝ,ℝ)) (n : ℤ)
    (period : ∀ t x (k : ℤ), q (t,x+k) = q (t,x)+k)
    (monotone : ∀ t, StrictMono (fun x => q (t,x)))
    (start : ∀ x, q (0,x) = x) (finish : ∀ x, q (1,x)=x+n) :
    ∃ H : (I × Annulus) ≃ₜ (I × Annulus),
      (∀ t z, (H (t,z)).1 = t) ∧ (∀ t (x : ℝ), H (t,(x:C₁),0) = (t,((q (t,x):ℝ):C₁),0)) ∧
      (∀ t z, H (t,z,1) = (t,z,1)) ∧ (∀ z, H (0,z)=(0,z)) ∧
      ∀ z : Annulus, H (1,z) = (1,z.1+((-(n:ℝ)*z.2.val:ℝ):C₁),z.2) := by
  let d := displacement q period
  have hd (t : I) (x : ℝ) : d (t,(x:C₁)) = q (t,x)-x := value_coe q period t x
  have hm (t : I) : StrictMono (fun x : ℝ => x+d (t,(x:C₁))) := by
    simpa only [hd,add_sub_cancel] using monotone t
  have h0 (z : C₁) : d (0,z) = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hd,start,sub_self]
  have h1 (z : C₁) : d (1,z) = n := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hd,finish]; ring
  refine ⟨track d hm,fun _ _ => rfl,?_,fun t z => congrArg (Prod.mk t) (boundaries d t z).2,
    fun z => congrArg (Prod.mk 0) (endpoints d n h0 h1 z).1,
    fun z => congrArg (Prod.mk 1) (endpoints d n h0 h1 z).2⟩
  intro t x
  rw [track_apply,(boundaries d t (x:C₁)).1,hd]
  simp

/-- A loop of arbitrary circle homeomorphisms, based at the identity, has a
collar correction starting at the identity and ending at an integral twist.
All lifting, monotonicity and continuity data are constructed. -/
theorem regluing_circle (B : Family (⊤ : Subgroup (C₁ ≃ₜ C₁)))
    (h0 : ∀ z, (B.atTime 0).val z=z) (h1 : ∀ z, (B.atTime 1).val z=z) :
    ∃ (n : ℤ) (H : (I × Annulus) ≃ₜ (I × Annulus)),
      (∀ t z, (H (t,z)).1 = t) ∧ (∀ t z, H (t,z,0) = (t,(B.atTime t).val z,0)) ∧
      (∀ t z, H (t,z,1) = (t,z,1)) ∧ (∀ z, H (0,z)=(0,z)) ∧
      ∀ z : Annulus, H (1,z) = (1,z.1+((-(n:ℝ)*z.2.val:ℝ):C₁),z.2) := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F : C(I × ℝ,C₁) := ⟨fun u => (B.atTime u.1).val (u.2:C₁),
    B.forward.comp (continuous_fst.prodMk (AddCircle.continuous_mk' (1:ℝ) |>.comp continuous_snd))⟩
  let q := cov.liftHomotopy F (ContinuousMap.id ℝ) (fun x => h0 (x:C₁))
  have over (t : I) (x : ℝ) : ((q (t,x):ℝ):C₁) = (B.atTime t).val (x:C₁) :=
    congrFun (cov.liftHomotopy_lifts F (ContinuousMap.id ℝ) _) (t,x)
  have start (x : ℝ) : q (0,x)=x := cov.liftHomotopy_zero _ _ _ x
  have period (t : I) (x : ℝ) (k : ℤ) : q (t,x+k) = q (t,x)+k := by
    have eqn : (fun u : I => q (u,x+k)) = (fun u => q (u,x)+k) := by
      apply cov.eq_of_comp_eq (q.continuous.comp (continuous_id.prodMk continuous_const))
        ((q.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const) _ 0
        (by change q (0,x+k)=q (0,x)+k; rw [start,start])
      funext u
      change ((q (u,x+k):ℝ):C₁) = ((q (u,x)+k:ℝ):C₁)
      simp only [over,AddCircle.coe_add,castInt,add_zero]
    exact congrFun eqn t
  have mono (t : I) : StrictMono (fun x : ℝ => q (t,x)) := by
    have inj : Injective (fun x : ℝ => q (t,x)) := by
      intro a b eqn
      have h := (B.atTime t).val.injective ((over t a).symm.trans ((congrArg ((↑) : ℝ → C₁) eqn).trans (over t b)))
      obtain ⟨k,hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
      change k • (1:ℝ) = a-b at hk
      simp only [zsmul_eq_mul,mul_one] at hk
      have ab : a=b+k := by linarith
      change q (t,a)=q (t,b) at eqn
      rw [ab,period] at eqn
      linarith
    have hc : Continuous (fun x : ℝ => q (t,x)) := q.continuous.comp (continuous_const.prodMk continuous_id)
    rcases hc.strictMono_of_inj inj with inc | dec
    · exact inc
    · have a := dec (show (0:ℝ)<1 by norm_num)
      have b := period t 0 1
      norm_num at b
      change q (t,1)<q (t,0) at a
      linarith
  have liftZero : ((q (1,0):ℝ):C₁) = (0:ℝ) := (over 1 0).trans (h1 _)
  obtain ⟨n,hn⟩ := QuotientAddGroup.eq_iff_sub_mem.mp liftZero
  change n • (1:ℝ) = q (1,0)-0 at hn
  simp only [zsmul_eq_mul,mul_one,sub_zero] at hn
  have finish : (fun x : ℝ => q (1,x)) = (fun x : ℝ => x+n) := by
    apply cov.eq_of_comp_eq (q.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_id.add continuous_const) _ 0 (by change q (1,0)=0+(n:ℝ); simpa using hn.symm)
    funext x
    change ((q (1,x):ℝ):C₁) = ((x+n:ℝ):C₁)
    simp only [over,h1,AddCircle.coe_add,castInt,add_zero]
  obtain ⟨H,a,b,c,e,v⟩ := regluing q n period mono start (congrFun finish)
  refine ⟨n,H,a,?_,c,e,v⟩
  intro t z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact (b t x).trans (by rw [over])

/-- Two boundary isotopies with the same starting restriction and with both
ending at the identity can be matched throughout by a signed collar twist. -/
theorem match_boundaries (plus minus : Family (⊤ : Subgroup (C₁ ≃ₜ C₁)))
    (start : plus.atTime 0=minus.atTime 0) (hp : plus.atTime 1=1) (hm : minus.atTime 1=1) :
    ∃ (n : ℤ) (H : (I × Annulus) ≃ₜ (I × Annulus)),
      (∀ t z, (H (t,z)).1 = t) ∧
      (∀ t z, H (t,(minus.atTime t).val z,0) = (t,(plus.atTime t).val z,0)) ∧
      (∀ t z, H (t,z,1) = (t,z,1)) ∧ (∀ z, H (0,z)=(0,z)) ∧
      ∀ z : Annulus, H (1,z) = (1,z.1+((-(n:ℝ)*z.2.val:ℝ):C₁),z.2) := by
  let B := plus.mul minus.inv
  have b0 : B.atTime 0=1 := by simp [B,Family.mul,Family.inv,start]
  have b1 : B.atTime 1=1 := by simp [B,Family.mul,Family.inv,hp,hm]
  obtain ⟨n,H,a,b,c,e,v⟩ := regluing_circle B (fun z => by rw [b0]; rfl) (fun z => by rw [b1]; rfl)
  refine ⟨n,H,a,?_,c,e,v⟩
  intro t z
  rw [b]
  change (t,(plus.atTime t).val ((minus.atTime t).val.symm ((minus.atTime t).val z)),(0:I))=_
  rw [Homeomorph.symm_apply_apply]

end EmbeddedSurfaces.Geometry.Labels.Collar
