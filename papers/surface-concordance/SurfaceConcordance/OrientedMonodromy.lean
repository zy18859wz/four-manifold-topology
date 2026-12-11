import SurfaceConcordance.OrientedLine

/-! The first Stiefel–Whitney orientation character of the sign line,
computed on its unit frame cover. The cycle of each actual unordered
circle is the once-around loop. -/
noncomputable section
namespace SurfaceConcordance.SignLine
open Set Topology FamilyParity CircleCount
open scoped Classical
variable {M Y : Type*} [TopologicalSpace M] {A : M → Y}

def frameProjection (q : UnitFrames A) : UnorderedDouble A := projection q.val

def fiberEquiv (u : UnorderedDouble A) :
    (frameProjection ⁻¹' {u}) ≃ (forgetOrder ⁻¹' {u}) where
  toFun z := ⟨(frameHomeo A).symm z.val, by
    change forgetOrder _ = u
    rw [← frame_over,(frameHomeo A).apply_symm_apply]
    exact z.property⟩
  invFun z := ⟨frameHomeo A z.val,z.property⟩
  left_inv z := Subtype.ext ((frameHomeo A).apply_symm_apply _)
  right_inv z := Subtype.ext ((frameHomeo A).symm_apply_apply _)

def frameNumbering (u : UnorderedDouble A) :
    (frameProjection ⁻¹' {u}) ≃ Fin 2 :=
  (fiberEquiv u).trans (HeightCrossings.orderingSheets u)

variable [T2Space M]

theorem frameCover : IsCoveringMap (frameProjection (A:=A)) := by
  rw [← IsCoveringMap.comp_homeomorph_iff (frameHomeo A)]
  exact OrderedDouble.isCoveringMap_forgetOrder

/-- The orientation character as a homomorphism from the actual fundamental
group. Multiplication in the target is addition modulo two. -/
def orientationCharacter (u : UnorderedDouble A) :
    FundamentalGroup (UnorderedDouble A) u →* Multiplicative (ZMod 2) :=
  BoundaryParity.character frameCover u (frameNumbering u)

/-- On a singular edge, compare the transported unit frame with the
chosen unit frame at the terminal vertex. -/
def w1Cochain {x y : UnorderedDouble A} (a : Path x y) : ZMod 2 :=
  transportBit frameCover frameNumbering a

theorem w1_cocycle (σ : C(I × I, UnorderedDouble A)) :
    w1Cochain (leg₀.map σ.continuous) + w1Cochain (leg₁.map σ.continuous) +
      w1Cochain (hypotenuse.map σ.continuous) = 0 :=
  triangle_sum frameCover frameNumbering σ

theorem w1_loop {x : UnorderedDouble A} (a : Path x x) :
    w1Cochain a =
      (orientationCharacter x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))).toAdd := by
  rw [orientationCharacter,BoundaryParity.character_apply]
  unfold w1Cochain transportBit BoundaryParity.changesSheet
  by_cases h : frameCover.monodromy (Path.Homotopic.Quotient.mk a) ((frameNumbering x).symm 0) =
      (frameNumbering x).symm 0
  · rw [ite_eq_left h,ite_eq_right (not_not.mpr h)]
  · rw [ite_eq_right h,ite_eq_left h]

/-- This compares actual parallel transport of frames with the two-sheet
cocycle for each singular edge, with compatible choices at the vertices. -/
theorem w1_edge {x y : UnorderedDouble A} (a : Path x y) :
    w1Cochain a = transportBit OrderedDouble.isCoveringMap_forgetOrder HeightCrossings.orderingSheets a := by
  let z := (HeightCrossings.orderingSheets x).symm 0
  let hp := OrderedDouble.isCoveringMap_forgetOrder (A:=A)
  let l := hp.liftPath a z.val (a.source.trans z.property.symm)
  have proj : forgetOrder ∘ l = a := hp.liftPath_lifts _ _ _
  have start : l 0 = z.val := hp.liftPath_zero _ _ _
  have eq : frameCover.monodromy (Path.Homotopic.Quotient.mk a) ((frameNumbering x).symm 0) =
      (fiberEquiv y).symm (hp.monodromy (Path.Homotopic.Quotient.mk a) z) := by
    apply Subtype.ext
    exact frameCover.monodromy_eq_apply_one (Γ := ⟨_, (frameHomeo A).continuous.comp l.continuous⟩) proj
      (congrArg (frameHomeo A) start)
  unfold w1Cochain transportBit
  rw [eq]
  have cmp : (fiberEquiv y).symm (hp.monodromy (Path.Homotopic.Quotient.mk a) z) =
      (frameNumbering y).symm 0 ↔ hp.monodromy (Path.Homotopic.Quotient.mk a) z =
        (HeightCrossings.orderingSheets y).symm 0 := (fiberEquiv y).symm.injective.eq_iff
  by_cases h : hp.monodromy (Path.Homotopic.Quotient.mk a) z =
      (HeightCrossings.orderingSheets y).symm 0
  · rw [ite_eq_left (cmp.mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt cmp.mp h),ite_eq_right h]

def w1Circle (f : C(Round,UnorderedDouble A)) : ZMod 2 :=
  (orientationCharacter (f ((0:ℝ) : Round))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circuit.map f.continuous)))).toAdd

theorem w1_circle (f : C(Round,UnorderedDouble A)) (inj : Function.Injective f) :
    w1Circle f = if IsConnected (forgetOrder ⁻¹' range f) then 1 else 0 := by
  unfold w1Circle
  rw [← w1_loop,w1_edge]
  exact circuit_bit OrderedDouble.isCoveringMap_forgetOrder HeightCrossings.orderingSheets f inj

theorem w1_circle_any_numbering (f : C(Round,UnorderedDouble A)) (inj : Function.Injective f)
    (s : ∀ x : UnorderedDouble A, (frameProjection ⁻¹' {x}) ≃ Fin 2) :
    transportBit frameCover s (circuit.map f.continuous) = w1Circle f := by
  rw [circuit_bit frameCover s f inj,w1_circle f inj,
    ← (frameHomeo A).isConnected_preimage (s := frameProjection ⁻¹' range f)]
  rfl

variable {G : Type*} [Group G] {H : Subgroup G}
    (d : OrderedDouble A → Label H) (D : Coordinate H)

/-- Sum the evaluations on the component fundamental cycles. Any family of
continuous injective parametrizations with the specified images is allowed. -/
theorem coordinate_w1 [Finite (Crossed A H d)] [Fintype (LabelComponents d D)]
    (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round))
    (f : LabelComponents d D → C(Round,UnorderedDouble A))
    (inj : ∀ k, Function.Injective (f k)) (ran : ∀ k, range (f k) = componentSet k.val) :
    genericVector d D = ∑ k, w1Circle (f k) := by
  rw [coordinate_as_sum d D circles]
  apply Finset.sum_congr rfl
  intro k _
  rw [w1_circle _ (inj k),ran]
  rfl

end SurfaceConcordance.SignLine
