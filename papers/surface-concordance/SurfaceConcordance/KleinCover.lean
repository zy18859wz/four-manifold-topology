import SurfaceConcordance.KleinQuotient
import SurfaceConcordance.AsphericalInputs
import Mathlib.Topology.Instances.ZMultiples

/-! The universal covering and its integral semidirect product of deck motions. -/
noncomputable section
namespace SurfaceConcordance.Klein
open Set Topology
open Band (half)
set_option maxHeartbeats 600000

@[ext] structure K where
  i : ℤ
  j : ℤ
  deriving DecidableEq

def prod (g h : K) : K := ⟨g.i + if g.j % 2 = 0 then h.i else -h.i,g.j+h.j⟩
def ident : K := ⟨0,0⟩
def inverse (g : K) : K := ⟨if g.j % 2 = 0 then -g.i else g.i,-g.j⟩

instance : Group K where
  mul := prod
  one := ident
  inv := inverse
  mul_assoc := by
    intro x y z
    change prod (prod x y) z = prod x (prod y z)
    apply K.ext <;> simp only [prod] <;> (try split_ifs) <;> omega
  one_mul := by
    intro x
    change prod ident x = x
    apply K.ext <;> simp only [prod,ident,inverse] <;> (try split_ifs) <;> omega
  mul_one := by
    intro x
    change prod x ident = x
    apply K.ext <;> simp only [prod,ident,inverse] <;> (try split_ifs) <;> omega
  inv_mul_cancel := by
    intro x
    change prod (inverse x) x = ident
    apply K.ext <;> simp only [prod,ident,inverse] <;> (try split_ifs) <;> omega

abbrev U := (I × ℝ) × ℝ
def act (g : K) (x : U) : U :=
  ((if g.j % 2 = 0 then x.1.1 else unitInterval.symm x.1.1,
    (g.i:ℝ) + if g.j % 2 = 0 then x.1.2 else -x.1.2),x.2+g.j)

instance : MulAction K U where
  smul := act
  one_smul x := by
    change act ⟨0,0⟩ x = _
    simp [act]
  mul_smul g h x := by
    change act ⟨g.i + if g.j % 2 = 0 then h.i else -h.i,g.j+h.j⟩ x = act g (act h x)
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [act,Int.cast_add]
    · split_ifs <;> first | rfl | exact (unitInterval.symm_symm _).symm | omega
    · split_ifs <;> first | omega | push_cast; ring
    · ring

theorem act_cont (g : K) : Continuous (fun p : U => g • p) := by
  change Continuous (act g)
  unfold act
  split_ifs <;> fun_prop

def walk (g : K) : U ≃ₜ U :=
  { MulAction.toPerm g with
    continuous_toFun := act_cont g
    continuous_invFun := act_cont g⁻¹ }

def piV (z : U) : V := joint.q ((z.1.1,(z.1.2:Circle)),((z.2/2:ℝ):Circle))

theorem open_piV : IsOpenQuotientMap piV := by
  have h : IsOpenQuotientMap ((↑) : ℝ → Circle) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isOpenQuotientMap
  let d : ℝ ≃ₜ ℝ := ⟨⟨fun s => s/2,fun s => s*2,by intro;dsimp;ring,by intro;dsimp;ring⟩,
    by fun_prop, by fun_prop⟩
  exact joint.quotient.comp ((IsOpenQuotientMap.id.prodMap h).prodMap (h.comp d.isOpenQuotientMap))

theorem int_shift (x : ℝ) (i : ℤ) : (((i:ℝ)+x:ℝ):Circle) = x := by
  rw [AddCircle.coe_add,int_zero,zero_add]

theorem congruent {x y : ℝ} (h : (x:Circle) = (y:Circle)) : ∃ i : ℤ, (i:ℝ)+y = x := by
  have h' : ((x-y:ℝ):Circle) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff _).mp h'
  simp at hi
  exact ⟨i,by linarith⟩

theorem deck_invariant (g : K) (x : U) : piV (g • x) = piV x := by
  change piV (act g x) = _
  rcases Int.even_or_odd' g.j with ⟨j,h|h⟩
  · have t : g.j % 2 = 0 := by omega
    simp only [piV,act,t,ite_true,int_shift]
    rw [h,show (x.2+((2*j:ℤ):ℝ))/2 = (j:ℝ)+x.2/2 by push_cast;ring,int_shift]
  · have t : g.j % 2 ≠ 0 := by omega
    simp only [piV,act,if_neg t,int_shift,AddCircle.coe_neg]
    rw [h,show (x.2+((2*j+1:ℤ):ℝ))/2 = (j:ℝ)+(x.2/2+1/2) by push_cast;ring,
      int_shift,AddCircle.coe_add]
    exact joint.q_turn ((x.1.1,(x.1.2:Circle)),((x.2/2:ℝ):Circle))

theorem orbit_iff (x y : U) : piV x = piV y ↔ x ∈ MulAction.orbit K y := by
  constructor
  · intro h
    rcases (joint.eq _ _).mp h.symm with e|e
    · have r : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) e
      obtain ⟨i,hi⟩ := congruent (x:=x.1.2) (y:=y.1.2) (congrArg (fun z => z.1.2) e)
      obtain ⟨j,hj⟩ := congruent (x:=x.2/2) (y:=y.2/2) (congrArg Prod.snd e)
      refine ⟨⟨i,2*j⟩,?_⟩
      change act ⟨i,2*j⟩ y = x
      have t : 2*j%2 = 0 := by omega
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [act,t,ite_true,Int.cast_mul,Int.cast_ofNat]
      · exact r.symm
      · exact hi
      · linarith
    · have r : x.1.1 = unitInterval.symm y.1.1 := congrArg (fun z => z.1.1) e
      have θ : (x.1.2:Circle) = -(y.1.2:Circle) := congrArg (fun z => z.1.2) e
      have s : ((x.2/2:ℝ):Circle) = ((y.2/2:ℝ):Circle) + half := congrArg Prod.snd e
      unfold half at s
      rw [← AddCircle.coe_add] at s
      rw [← AddCircle.coe_neg] at θ
      obtain ⟨i,hi⟩ := congruent θ
      obtain ⟨j,hj⟩ := congruent s
      refine ⟨⟨i,2*j+1⟩,?_⟩
      change act ⟨i,2*j+1⟩ y = x
      have t : (2*j+1)%2 ≠ 0 := by omega
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [act,if_neg t,Int.cast_add,Int.cast_one,
        Int.cast_mul,Int.cast_ofNat]
      · exact r.symm
      · exact hi
      · linarith
  · rintro ⟨g,rfl⟩
    exact deck_invariant g y

theorem small_integer {x y z : ℝ} {j : ℤ} (hx : x ∈ Ioo (z-1/3) (z+1/3))
    (hy : y ∈ Ioo (z-1/3) (z+1/3)) (eq : y = x + j) : j = 0 := by
  have u : (j:ℝ) < 1 := by linarith [hx.1,hy.2]
  have l : (-1:ℝ) < j := by linarith [hx.2,hy.1]
  have : j < 1 := by exact_mod_cast u
  have : -1 < j := by exact_mod_cast l
  omega

theorem quotient_cover : IsQuotientCoveringMap piV K where
  toIsQuotientMap := open_piV.isQuotientMap
  continuous_const_smul := act_cont
  apply_eq_iff_mem_orbit := orbit_iff _ _
  disjoint z := by
    let B (x : ℝ) := Ioo (x-1/3) (x+1/3)
    let W : Set U := {y | y.1.2 ∈ B z.1.2 ∧ y.2 ∈ B z.2}
    have op : IsOpen W := (isOpen_Ioo.preimage continuous_fst.snd).inter
      (isOpen_Ioo.preimage continuous_snd)
    refine ⟨W,op.mem_nhds (by simp [W,B]),?_⟩
    rintro g ⟨_,⟨x,hx,rfl⟩,hy⟩
    have h : g.j = 0 := small_integer hx.2 hy.2 rfl
    have k : g.i = 0 := small_integer hx.1 hy.1 (by
      change (act g x).1.2 = _
      simp [act,h,add_comm])
    exact K.ext k h

theorem contractible : ContractibleSpace U := by
  letI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  infer_instance

theorem aspherical : HasContractibleCover V :=
  ⟨U,inferInstance,⟨piV,open_piV.continuous⟩,quotient_cover.isCoveringMap,open_piV.surjective,contractible⟩

def origin : U := ((0,0),0)
def base := piV origin

/-- Mathlib multiplies g*h by traversing h first. Lifting paths thus
identifies its group with the opposite of the left deck group. -/
def piEquiv : FundamentalGroup V base ≃* Kᵐᵒᵖ := by
  letI := contractible
  exact quotient_cover.fundamentalGroupEquiv ⟨origin,rfl⟩

end SurfaceConcordance.Klein


