import SurfaceConcordance.KleinCover
import SurfaceConcordance.GraphGroup
import SurfaceConcordance.ConcatTrack

/-! Based paths in the actual band, with the pole on their common boundary. -/
noncomputable section
namespace SurfaceConcordance.Klein
open Concat MulOpposite
set_option maxHeartbeats 500000

def step (n : ℤ) : K := ⟨n,1⟩
def horizontal (n : ℤ) : K := ⟨n,0⟩
def boundaryMotion : K := ⟨0,2⟩

theorem step_square (n : ℤ) : step n ^ 2 = boundaryMotion := by
  rw [pow_two]
  change prod (step n) (step n) = _
  simp [prod,step,boundaryMotion]

theorem normal_form (g : K) : prod (horizontal g.i) ⟨0,g.j⟩ = g := by
  simp [prod,horizontal]

theorem klein_relation : step 0 * horizontal 1 = (horizontal 1)⁻¹ * step 0 := by decide

def winding : K →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd g.j
  map_one' := rfl
  map_mul' _ _ := rfl

def midpoint (n : ℤ) : U := ((mid,(n:ℝ)/2),0)

def access (n : ℤ) : Path origin (midpoint n) where
  toFun t := ((low t,(n:ℝ)*(t:ℝ)/2),0)
  continuous_toFun := (low_cont.prodMk (by fun_prop)).prodMk continuous_const
  source' := by simp [origin,low]
  target' := by simp [midpoint,mid]

def lap (n : ℤ) : Path (midpoint n) (step n • midpoint n) where
  toFun t := ((mid,(n:ℝ)/2),t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := by
    change ((mid,(n:ℝ)/2),(↑(1:I):ℝ)) = act (step n) (midpoint n)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Subtype.ext
      change (1:ℝ)/2 = 1-1/2
      norm_num
    · change (n:ℝ)/2 = (n:ℝ) + -((n:ℝ)/2)
      ring
    · change (1:ℝ) = 0 + ((1:ℤ):ℝ)
      norm_num

def closing (n : ℤ) : Path (step n • midpoint n) (step n • origin) :=
  (access n).symm.map (act_cont (step n))

def coreLift (n : ℤ) : Path origin (step n • origin) :=
  (access n).trans ((lap n).trans (closing n))

theorem access_band (n : ℤ) (t : I) :
    piV (access n t) = band n (reflect.q (low t,0)) := by
  change joint.q ((low t,(((n:ℝ)*(t:ℝ)/2:ℝ):Circle)),((0/2:ℝ):Circle)) =
    joint.q ((low t,(((n:ℝ)*((t:ℝ)/2):ℝ):Circle)),0)
  rw [mul_div_assoc,zero_div,AddCircle.coe_zero]

theorem lap_band (n : ℤ) (t : I) :
    piV (lap n t) = band n (reflect.q (mid,(((t:ℝ)/2:ℝ):Circle))) := by
  change joint.q ((mid,(((n:ℝ)/2:ℝ):Circle)),_) =
    joint.q ((mid,(((n:ℝ)*(1/2):ℝ):Circle)),_)
  rw [mul_one_div]
  rfl

theorem closing_band (n : ℤ) (t : I) :
    piV (closing n t) = band n (reflect.q (low (unitInterval.symm t),0)) :=
  (deck_invariant (step n) _).trans (access_band _ _)

def rimLift : Path origin (boundaryMotion • origin) where
  toFun t := ((0,0),2*(t:ℝ))
  continuous_toFun := by fun_prop
  source' := by simp [origin]
  target' := by
    change ((0,0),2*(↑(1:I):ℝ)) = act boundaryMotion origin
    simp [act,origin,boundaryMotion]

theorem rimLift_band (n : ℤ) (t : I) : piV (rimLift t) = band n (rim ((t:ℝ):Circle)) := by
  rw [common_boundary]
  change joint.q ((0,((0:ℝ):Circle)),((2*(t:ℝ)/2:ℝ):Circle)) = joint.q ((0,0),((t:ℝ):Circle))
  rw [AddCircle.coe_zero,show 2*(t:ℝ)/2 = t by ring]

def projected {g : K} (p : Path origin (g • origin)) : Path base base where
  toFun t := piV (p t)
  continuous_toFun := open_piV.continuous.comp p.continuous
  source' := by rw [p.source]; rfl
  target' := by rw [p.target,deck_invariant]; rfl

def element {g : K} (p : Path origin (g • origin)) : FundamentalGroup V base :=
  FundamentalGroup.fromPath ⟦projected (g:=g) p⟧

theorem element_eq {g : K} (p : Path origin (g • origin)) :
    piEquiv (element (g:=g) p) = op g :=
  quotient_cover.fundamentalGroupToMulOpposite_apply_mk_eq
    (e:=⟨origin,rfl⟩) (γ:=projected (g:=g) p) (Γ:=p.toContinuousMap)
    (g:=g) rfl p.source p.target

def core (n : ℤ) : FundamentalGroup V base := element (g:=step n) (coreLift n)
def boundary : FundamentalGroup V base := element (g:=boundaryMotion) rimLift

@[simp] theorem pi_core (n : ℤ) : piEquiv (core n) = op (step n) :=
  element_eq (g:=step n) (coreLift n)

@[simp] theorem pi_boundary : piEquiv boundary = op boundaryMotion :=
  element_eq (g:=boundaryMotion) rimLift

theorem core_squared (n : ℤ) : core n ^ 2 = boundary := by
  apply piEquiv.injective
  rw [map_pow,pi_core,pi_boundary,← op_pow,step_square]

theorem boundary_infinite (n : ℤ) (h : boundary ^ n = 1) : n = 0 := by
  have a := congrArg piEquiv h
  rw [map_zpow,pi_boundary,map_one,← op_zpow,← op_one] at a
  have b := congrArg winding (op_injective a)
  rw [map_zpow,map_one] at b
  have e := congrArg Multiplicative.toAdd b
  change n • (2:ℤ) = 0 at e
  rw [smul_eq_mul] at e
  omega

theorem distinct : Function.Injective core := by
  intro i j h
  have eq := congrArg piEquiv h
  rw [pi_core,pi_core] at eq
  exact congrArg K.i (op_injective eq)

def dihedral (m : ℕ) : K →* DihedralGroup m where
  toFun k := if k.j % 2 = 0 then .r (k.i : ZMod m) else .sr (-(k.i : ZMod m))
  map_one' := by
    change DihedralGroup.r ((0:ℤ) : ZMod m) = 1
    rw [Int.cast_zero,DihedralGroup.r_zero]
  map_mul' g h := by
    change (if (g.j+h.j)%2 = 0 then DihedralGroup.r ((prod g h).i : ZMod m)
      else DihedralGroup.sr (-((prod g h).i:ZMod m))) = _
    simp only [prod]
    split_ifs <;> first | exfalso; omega | simp [sub_eq_add_neg,add_comm]

def detect : FundamentalGroup V base →* DihedralGroup 0 :=
  (dihedral 0).comp ((MulEquiv.inv' K).symm.toMonoidHom.comp piEquiv.toMonoidHom)

theorem detect_core (n : ℤ) : detect (core n) = .sr (-n:ℤ) := by
  change dihedral 0 ((piEquiv (core n)).unop)⁻¹ = _
  rw [pi_core,unop_op,map_inv]
  suffices ∀ m : ℕ, (dihedral m (step n))⁻¹ = .sr (-(n:ZMod m)) by
    rw [this 0]
    exact congrArg (fun v : ℤ => DihedralGroup.sr (n:=0) (-v)) Int.cast_id
  intro m
  exact DihedralGroup.inv_sr _

theorem detect_boundary : detect boundary = 1 := by
  rw [← core_squared 0,map_pow,detect_core,pow_two]
  exact DihedralGroup.sr_mul_self (n:=0) _

end SurfaceConcordance.Klein



