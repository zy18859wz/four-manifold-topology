import SurfaceConcordance.CrossedSphere
import SurfaceConcordance.QiaoPaths
import SurfaceConcordance.InsertSupport

/-! §6.1. The full fundamental-group element before collapsing to double cosets.
Paths are based in the spatial target. Coincidences test *both* target coordinates. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open CircleCount CategoryTheory Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace M] {x : X}

def Raw {Y : Type*} (A : M → Y) :=
  {k : ConnectedComponents (UnorderedDouble A) //
    Nonempty (componentSet k ≃ₜ AddCircle (1:ℝ)) ∧ IsConnected (orderedOver k)}

def pick {Y : Type*} {A : M → Y} (k : Raw A) : OrderedDouble A :=
  k.property.2.nonempty.choose

theorem pick_mem {Y : Type*} {A : M → Y} (k : Raw A) : pick k ∈ orderedOver k.val :=
  k.property.2.nonempty.choose_spec

variable (a : C(M,X)) (m : M) (ν : Path x (a m)) (A : C(M,X × I))
  (ha : ∀ z, a z = (A z).1)

def underlying (q : OrderedDouble A) : FundamentalGroup X (a m) :=
  loopFromPaths (FundamentalGroupoid.map a)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath m q.val.1⟧)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath m q.val.2⟧)
    (congrArg FundamentalGroupoid.mk ((ha _).trans ((congrArg Prod.fst q.property.2).trans (ha _).symm)))

def rebase (γ : Path x (a m)) : FundamentalGroup X (a m) →* FundamentalGroup X x where
  toFun g := .of (FundamentalGroupoid.fromPath ⟦γ⟧ ≫ g.asHom ≫ inv (FundamentalGroupoid.fromPath ⟦γ⟧))
  map_one' := by apply End.ext; simp
  map_mul' g h := by apply End.ext; simp [Category.assoc]

def element (q : OrderedDouble A) : FundamentalGroup X x :=
  rebase a m ν (underlying a m A ha q)

private theorem faithful : Function.Injective (label (pointedSubgroup a m)) := by
  intro g h e
  obtain ⟨u,⟨b,rfl⟩,v,⟨c,rfl⟩,he⟩ := DoubleCoset.eq.mp e
  rw [Subsingleton.elim b 1,Subsingleton.elim c 1,map_one,one_mul,mul_one] at he
  exact he.symm

theorem element_constant {u w : OrderedDouble A} (h : Joined u w) :
    element a m ν A ha u = element a m ν A ha w := by
  apply congrArg (rebase a m ν)
  apply faithful a m
  exact fiberPairLabel_eq_of_joined a m
    ⟨_,continuous_fst.comp continuous_subtype_val⟩
    ⟨_,continuous_snd.comp continuous_subtype_val⟩
    (fun q => (ha _).trans ((congrArg Prod.fst q.property.2).trans (ha _).symm)) h.symm

theorem element_swap (q : OrderedDouble A) :
    element a m ν A ha q.swap = (element a m ν A ha q)⁻¹ := by
  unfold element
  rw [← map_inv]
  apply congrArg (rebase a m ν)
  apply faithful a m
  exact fiberPairLabel_swap a m
    ((ha _).trans ((congrArg Prod.fst q.property.2).trans (ha _).symm))

theorem element_order [T2Space M] (k : Raw A) (q : OrderedDouble A)
    (hq : q ∈ orderedOver k.val) (ne : element a m ν A ha q ≠ 1) :
    orderOf (element a m ν A ha q) = 2 := by
  have im := element_constant a m ν A ha (joined_swap_over_circle k.property.1 k.property.2 hq)
  rw [element_swap] at im
  apply orderOf_eq_prime
  · rw [pow_two,show element a m ν A ha q * element a m ν A ha q =
      element a m ν A ha q * (element a m ν A ha q)⁻¹ from congrArg (_ * ·) im,mul_inv_cancel]
  · exact ne

variable [PathConnectedSpace E] (p : C(E,X)) (v : E) (L : C(M,E))
  (lift : ∀ z, p (L z) = (A z).1) (γ : Path v (L m))

theorem label_element (z : OrderedDouble A) :
    SpatialCount.mapLabel p v A L lift z =
      label (pointedSubgroup p v) (element (p.comp L) m (γ.map p.continuous) A lift z) := by
  unfold SpatialCount.mapLabel
  rw [Qiao.label_from_source p v L m γ _
    (PathConnectedSpace.somePath m z.val.1) (PathConnectedSpace.somePath m z.val.2)]
  apply congrArg (label _)
  apply End.ext
  simp only [Qiao.sheetLabel,element,rebase,MonoidHom.coe_mk,OneHom.coe_mk,underlying,
    loopFromPaths,Category.assoc]
  rfl

theorem on_raw [LocallyPathConnectedSpace X] (cov : IsCoveringMap (p : E → X)) (k : Raw A)
    (z : OrderedDouble A) (hz : z ∈ orderedOver k.val) :
    SpatialCount.mapLabel p v A L lift z =
      label (pointedSubgroup p v) (element (p.comp L) m (γ.map p.continuous) A lift (pick k)) :=
  ((SpatialCount.locallyConstant p v A L lift cov).apply_eq_of_isPreconnected
    k.property.2.isPreconnected hz (pick_mem k)).trans (label_element m A p v L lift γ _)

end SurfaceConcordance.Sphere
