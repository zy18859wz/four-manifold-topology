import SurfaceConcordance.CohomComparison
import SurfaceConcordance.CohomBar

/-! The singular degree-one quotient, and its integral comparison with
the group cohomology quotient. -/
noncomputable section
namespace SurfaceConcordance.LocalOne
variable {S M : Type*} [TopologicalSpace S] [AddCommGroup M] {v : S}
    (b : ∀ x : S, Path v x) (ρ : Representation ℤ (FundamentalGroup S v) M)

def cycles : Submodule ℤ (∀ x y : S, Path x y → M) where
  carrier := {c | SingularCocycle b ρ c}
  zero_mem' := by
    intro x y z p q r _
    simp
  add_mem' := by
    intro c d hc hd x y z p q r h
    simp only [Pi.add_apply,hc p q r h,hd p q r h,map_add]
    abel
  smul_mem' := by
    intro a c hc x y z p q r h
    simp only [Pi.smul_apply,hc p q r h,smul_add,map_smul]

def coboundary : (S → M) →ₗ[ℤ] cycles b ρ where
  toFun m := ⟨fun x y p => ρ (hol b p) (m x) - m y,principal b ρ m⟩
  map_add' m n := by
    apply Subtype.ext
    funext x y p
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    abel
  map_smul' k m := by
    apply Subtype.ext
    funext x y p
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

abbrev H1 := (cycles b ρ) ⧸ (coboundary b ρ).range

theorem vanishing_iff (hb : b v = Path.refl v) : Subsingleton (H1 b ρ) ↔ H1Vanishing ρ := by
  rw [← singular_iff b ρ hb]
  constructor
  · intro _ c hc
    let a : cycles b ρ := ⟨c,hc⟩
    have h : (Submodule.Quotient.mk a : H1 b ρ) = 0 := Subsingleton.elim _ _
    obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    refine ⟨m,fun x y p => ?_⟩
    exact congrArg (fun a : cycles b ρ => a.val x y p) hm.symm
  · intro h
    suffices hz : ∀ z : H1 b ρ, z = 0 from ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ c =>
      obtain ⟨m,hm⟩ := h c.val c.property
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨m,Subtype.ext (funext fun x => funext fun y => funext fun p => (hm p).symm)⟩

def fromGroup : (Bar.delta1 ρ).ker →ₗ[ℤ] cycles b ρ where
  toFun c := ⟨fun _ _ p => c.val (hol b p),by
    intro x y z p q r h
    dsimp only
    rw [← hol_congr b (filling_relation h),hol_trans,(Bar.mem_cocycle ρ c.val).mp c.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compare : Bar.Hup1 ρ →ₗ[ℤ] H1 b ρ :=
  Submodule.mapQ _ _ (fromGroup b ρ) (by
    rintro c ⟨m,hm⟩
    refine ⟨fun _ => m,Subtype.ext ?_⟩
    funext x y p
    exact congrFun hm (hol b p))

theorem compare_mk (c : (Bar.delta1 ρ).ker) :
    compare b ρ (Submodule.Quotient.mk c) = Submodule.Quotient.mk (fromGroup b ρ c) := rfl

variable (hb : b v = Path.refl v)
include hb

theorem compare_injective : Function.Injective (compare b ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ c =>
    rw [compare_mk,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
    rintro ⟨m,hm⟩
    refine ⟨m v,funext fun g => ?_⟩
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have h := congrArg (fun a : cycles b ρ => a.val v v p) hm
    change ρ (hol b p) (m v) - m v = c.val (hol b p) at h
    rw [show hol b p = g from (hol_loop b hb p).trans
      (congrArg FundamentalGroup.fromPath hp)] at h
    exact h

theorem compare_surjective : Function.Surjective (compare b ρ) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ c =>
    have hc : SingularCocycle b ρ c.val := c.property
    let d : (Bar.delta1 ρ).ker := ⟨hc.loops,(Bar.mem_cocycle ρ _).mpr (hc.crossed hb)⟩
    refine ⟨Submodule.Quotient.mk d,?_⟩
    rw [compare_mk,Submodule.Quotient.eq]
    refine ⟨fun x => c.val v x (b x),Subtype.ext ?_⟩
    funext x y p
    have h := hc.homotopic (undo b p)
    rw [hc.trans,hc.trans,hol_mark b hb,map_one] at h
    change c.val v y (b y) + c.val v v (based b p) =
      c.val x y p + ρ (hol b p) (c.val v x (b x)) at h
    change ρ (hol b p) (c.val v x (b x)) - c.val v y (b y) =
      c.val v v (based b p) - c.val x y p
    rw [sub_eq_sub_iff_add_eq_add,add_comm,← h,add_comm]

def comparison (hb : b v = Path.refl v) : Bar.Hup1 ρ ≃ₗ[ℤ] H1 b ρ :=
  LinearEquiv.ofBijective (compare b ρ) ⟨compare_injective b ρ hb,compare_surjective b ρ hb⟩

end SurfaceConcordance.LocalOne
