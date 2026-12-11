import SurfaceConcordance.InsertLabels

/-! Relabelling the Schneiderman–Teichner sum in the indicated cover.
A crossed circle can disappear if its element lies in the subgroup. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open CircleCount
open scoped Classical
variable {G : Type*} [Group G] (H : Subgroup G)

def transferAt (g : G) : ZMod 2 →+ ObstructionVector H :=
  if h : orderOf g = 2 ∧ label H g ≠ label H 1 then
    Finsupp.singleAddHom ⟨label H g,selfDual_of_square_mem H g
      ((show g ^ 2 = 1 by rw [← h.1,pow_orderOf_eq_one]).symm ▸ H.one_mem),h.2⟩
  else 0

def transfer : (G →₀ ZMod 2) →+ ObstructionVector H := Finsupp.liftAddHom (transferAt H)

theorem transfer_zero (D : Coordinate H)
    (no : ∀ g, label H g = D.val → orderOf g ≠ 2) (u : G →₀ ZMod 2) :
    transfer H u D = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single g a =>
    rw [transfer,Finsupp.liftAddHom_apply_single,transferAt]
    split
    · rename_i h
      simp only [Finsupp.singleAddHom_apply,Finsupp.single_apply]
      exact if_neg (fun e => no g (congrArg Subtype.val e) h.1)
    · simp

def weight (g : G) : G →₀ ZMod 2 :=
  if orderOf g = 2 then Finsupp.single g 1 else 0

theorem transfer_weight (g : G) (D : Coordinate H)
    (h : orderOf g = 2) (lab : label H g = D.val) :
    transfer H (weight g) = Finsupp.single D 1 := by
  have c : orderOf g = 2 ∧ label H g ≠ label H 1 :=
    ⟨h,fun e => D.property.2 (lab.symm.trans e)⟩
  rw [weight,if_pos h,transfer,Finsupp.liftAddHom_apply_single,transferAt,dif_pos c,
    Finsupp.singleAddHom_apply]
  exact congrArg (fun d => Finsupp.single d 1) (Subtype.ext lab)

variable {M X E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace M] {x : X} (a : C(M,X)) (m : M) (ν : Path x (a m))
    (A : C(M,X × I)) (ha : ∀ z, a z = (A z).1)
    [Finite (Raw A)]

def rawSum : FundamentalGroup X x →₀ ZMod 2 :=
  let _ := Fintype.ofFinite (Raw A)
  ∑ k : Raw A, weight (element a m ν A ha (pick k))

variable [PathConnectedSpace E] [LocallyPathConnectedSpace X] (p : C(E,X)) (v : E)
  (L : C(M,E)) (lift : ∀ z, p (L z) = (A z).1) (γ : Path v (L m))
  (cov : IsCoveringMap (p : E → X))

def forgetLabel {Y : Type*} {B : M → Y} {d : OrderedDouble B → Label H}
    (k : Crossed B H d) : Raw B :=
  ⟨k.val.1,k.property.1,k.property.2.1⟩

theorem forgetLabel_injective {Y : Type*} {B : M → Y} {d : OrderedDouble B → Label H} :
    Function.Injective (forgetLabel H (B:=B) (d:=d)) :=
  fun _ _ h => component_injective (congrArg Subtype.val h)

theorem finite_sphere_count {Y : Type*} {B : M → Y} [Finite (Raw B)] (d : OrderedDouble B → Label H) :
    Finite (Crossed B H d) :=
  Finite.of_injective _ (forgetLabel_injective H)

include cov in
theorem transfer_raw :
    letI := finite_sphere_count _ (SpatialCount.mapLabel p v A L lift)
    transfer (pointedSubgroup p v) (rawSum (p.comp L) m (γ.map p.continuous) A lift) =
      genericVector (SpatialCount.mapLabel p v A L lift) := by
  let J := pointedSubgroup p v
  let d := SpatialCount.mapLabel p v A L lift
  letI := finite_sphere_count J d
  letI := Fintype.ofFinite (Raw A)
  letI := Fintype.ofFinite (Crossed A J d)
  let g (k : Raw A) := element (p.comp L) m (γ.map p.continuous) A lift (pick k)
  have val (k : Raw A) (z : OrderedDouble A) (hz : z ∈ orderedOver k.val) :
      d z = label J (g k) := on_raw m A p v L lift γ cov k z hz
  unfold rawSum genericVector
  rw [map_sum]
  symm
  apply Fintype.sum_of_injective (forgetLabel J) (forgetLabel_injective J)
  · intro k hk
    have notok : ¬(orderOf (g k) = 2 ∧ label J (g k) ≠ label J 1) := by
      intro h
      let D : Coordinate J := ⟨label J (g k),
        selfDual_of_square_mem J (g k) ((show g k ^ 2 = 1 by rw [← h.1,pow_orderOf_eq_one]).symm ▸ J.one_mem),
        h.2⟩
      exact hk ⟨⟨(k.val,D),k.property.1,k.property.2,val k⟩,rfl⟩
    change transfer J (weight (g k)) = 0
    rw [weight]
    split
    · rw [transfer,Finsupp.liftAddHom_apply_single,transferAt,dif_neg notok]
      rfl
    · exact map_zero _
  · intro k
    let r := forgetLabel J k
    have lab : label J (g r) = k.val.2.val :=
      (val r _ (pick_mem r)).symm.trans (k.property.2.2 _ (pick_mem r))
    have ord : orderOf (g r) = 2 := element_order _ _ _ _ _ r _ (pick_mem r)
      (fun e => k.val.2.property.2 (lab.symm.trans (congrArg (label J) e)))
    exact (transfer_weight J (g r) k.val.2 ord lab).symm

end SurfaceConcordance.Sphere
