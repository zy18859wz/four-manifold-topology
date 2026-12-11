import SurfaceConcordance.EightPairing

/-! The ordered homotopy pullback for the self-intersection problem.
Use the two paths from the preimages to the common midpoint. -/
noncomputable section
namespace SurfaceConcordance.HQ
open Set Topology SpatialCount FamilyLocus
open scoped Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace E]
    (A : C(M,X × I)) (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (L : C(M,E)) (hL : ∀ x,p (L x) = (A x).1)

abbrev Arm := {z : M × C(I,X × I) // z.2 0 = A z.1}
abbrev Paths := {z : Arm A × Arm A // z.1.val.2 1 = z.2.val.2 1}
def exchange : C(Paths A,Paths A) :=
  ⟨fun z => ⟨z.val.swap,z.property.symm⟩, (continuous_swap.comp continuous_subtype_val).subtype_mk _⟩

def straight : C(M,Arm A) :=
  ⟨fun x => ⟨(x,.const _ (A x)),rfl⟩,by
    apply Continuous.subtype_mk
    apply continuous_id.prodMk
    exact ContinuousMap.continuous_const'.comp A.continuous⟩

def cycleMap : C(OrderedDouble A,Paths A) :=
  ⟨fun z => ⟨(straight A z.val.1,straight A z.val.2),z.property.2⟩,
    (((straight A).continuous.comp continuous_subtype_val.fst).prodMk
      ((straight A).continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩

theorem cycle_exchange (z : OrderedDouble A) :
    cycleMap A z.swap = exchange A (cycleMap A z) := rfl

def spatial : C(I × Arm A,X) := ⟨fun y => (y.2.val.2 y.1).1,
  (continuous_snd.subtype_val.snd.eval continuous_fst).fst⟩
def start : C(Arm A,E) := ⟨fun z => L z.val.1,L.continuous.comp continuous_subtype_val.fst⟩

include hL in
theorem init (z : Arm A) : spatial A (0,z) = p (start A L z) :=
  (congrArg Prod.fst z.property).trans (hL _).symm

def raise := hp.liftHomotopy (spatial A) (start A L) (init A p L hL)
def tip : C(Arm A,E) := ⟨fun a => raise A p hp L hL (1,a),
  (raise A p hp L hL).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem projects (t : I) (a : Arm A) : p (raise A p hp L hL (t,a)) = (a.val.2 t).1 :=
  congrFun (hp.liftHomotopy_lifts (spatial A) (start A L) (init A p L hL)) (t,a)

theorem tip_straight (x : M) : tip A p hp L hL (straight A x) = L x := by
  have c : Continuous (fun t => raise A p hp L hL (t,straight A x)) :=
    (raise A p hp L hL).continuous.comp (continuous_id.prodMk continuous_const)
  exact (hp.const_of_comp c (fun t s => (projects A p hp L hL t _).trans
    (projects A p hp L hL s (straight A x)).symm) 1 0).trans
    (hp.liftHomotopy_zero (spatial A) (start A L) (init A p L hL) (straight A x))

variable [PathConnectedSpace E] (v : E)
theorem same (z : Paths A) : p (tip A p hp L hL z.val.1) = p (tip A p hp L hL z.val.2) :=
  (projects A p hp L hL 1 z.val.1).trans ((congrArg Prod.fst z.property).trans
    (projects A p hp L hL 1 z.val.2).symm)

def tag (z : Paths A) : Label (pointedSubgroup p v) :=
  fiberPairLabel p v _ _ (same A p hp L hL z)

theorem tag_exchange (z : Paths A) :
    tag A p hp L hL v (exchange A z) = reverseLabel _ (tag A p hp L hL v z) :=
  fiberPairLabel_swap p v (same A p hp L hL z)

theorem tag_local [LocallyPathConnectedSpace X] : IsLocallyConstant (tag A p hp L hL v) :=
  fiberPairLabel_locallyConstant_of_localHomeomorph p v hp.isLocalHomeomorph
    ⟨fun z : Paths A => tip A p hp L hL z.val.1,(tip A p hp L hL).continuous.comp continuous_subtype_val.fst⟩
    ⟨fun z : Paths A => tip A p hp L hL z.val.2,(tip A p hp L hL).continuous.comp continuous_subtype_val.snd⟩
    (same A p hp L hL)

theorem tag_cycle (z : OrderedDouble A) :
    tag A p hp L hL v (cycleMap A z) = mapLabel p v A L hL z := by
  have eq (x y x' y' : E) (h : p x = p y) (k : p x' = p y') (u : x = x') (w : y = y') :
      fiberPairLabel p v x y h = fiberPairLabel p v x' y' k := by subst x y; rfl
  exact eq _ _ _ _ _ _ (tip_straight A p hp L hL z.val.1) (tip_straight A p hp L hL z.val.2)

end SurfaceConcordance.HQ
