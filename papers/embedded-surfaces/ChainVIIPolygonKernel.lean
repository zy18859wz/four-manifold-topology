import ChainVIIPolygonLift
import EmbeddedSurfaces.Surface.FillCircleLift
import Mathlib.Order.Preorder.Finite

/-! Finite actions on the banks of a filling polygon and their descent to
the ambient mapping class group. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Labels.PolygonLift
open MarkedCircle LabelDisk
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def quarter : C₁ := ((1/4 : ℝ) : C₁)
def threeQuarters : C₁ := ((3/4 : ℝ) : C₁)

private theorem opposite {x y : ℝ} (e : x+y=1) : - (x:C₁) = (y:C₁) := by
  apply neg_eq_of_add_eq_zero_left
  rw [← AddCircle.coe_add,add_comm y x,e,AddCircle.coe_period]

/-- A finite-to-one quotient of a marked circle has no nonidentity
deck transformation fixing three specified points. -/
theorem three_marks {Y : Type*} (π : C₁ → Y) (fin : ∀ y, (π ⁻¹' {y}).Finite)
    (a : C₁ ≃ₜ C₁) (over : ∀ z, π (a z) = π z)
    (zero : a 0 = 0) (first : a quarter = quarter) (second : a threeQuarters = threeQuarters) :
    a = Homeomorph.refl _ := by
  obtain ⟨b,L,inc,L0,L1,eqn⟩ := normalized a zero
  let K := Ico (0:ℝ) (0+1)
  have preserve : MapsTo L K K := fun x hx => by
    obtain ⟨h₀,h₁⟩ := hx
    refine ⟨L0 ▸ inc.monotone h₀,?_⟩
    simpa only [zero_add,L1] using inc (show x < 1 by simpa only [zero_add] using h₁)
  have inject : InjOn (fun x : ℝ => (x:C₁)) K := AddCircle.injOn_coe_Ico (1:ℝ) 0
  cases b with
  | true =>
    exfalso
    have hq : (1/4:ℝ)∈K := by constructor <;> norm_num
    have ht : (3/4:ℝ)∈K := by constructor <;> norm_num
    have h₁ := eqn (1/4)
    change (_:C₁) = -a quarter at h₁
    have h₂ := eqn (3/4)
    change (_:C₁) = -a threeQuarters at h₂
    rw [first] at h₁
    rw [second] at h₂
    have q := inject (preserve hq) ht (h₁.trans (opposite (show (1/4:ℝ)+3/4=1 by norm_num)))
    have t := inject (preserve ht) hq (h₂.trans (opposite (show (3/4:ℝ)+1/4=1 by norm_num)))
    have := inc (show (1/4:ℝ)<3/4 by norm_num)
    linarith
  | false =>
    apply Homeomorph.ext
    intro z
    let x := AddCircle.equivIco (1:ℝ) 0 z
    let D : Set ℝ := {v | v ∈ K ∧ π (v:C₁) = π z}
    have hD : D.Finite := by
      apply Set.Finite.of_finite_image (f := fun v : ℝ => (v:C₁))
      · exact (fin (π z)).subset (by rintro _ ⟨v,hv,rfl⟩; exact hv.2)
      · exact inject.mono fun _ hv => hv.1
    let _ := hD.to_subtype
    let liftD (v : D) : D := ⟨L v.val,preserve v.property.1,by
      rw [eqn]; exact (over _).trans v.property.2⟩
    have monotone : StrictMono liftD := fun _ _ h => inc h
    have atx : x.val ∈ D := ⟨x.property,congrArg π ((AddCircle.coe_equivIco : (x.val:C₁)=z))⟩
    have fixed : L x.val = x.val := congrArg Subtype.val (congrFun monotone.eq_id ⟨_,atx⟩)
    have q := eqn x.val
    change ((L x.val : ℝ):C₁) = a (x.val:C₁) at q
    rw [fixed,show (x.val:C₁) = z from AddCircle.coe_equivIco] at q
    exact q.symm

#print axioms three_marks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {S : ClosedOriented 2} (P : Polygon E S)
def rim (E : Type) [NormedAddCommGroup E] : Set (Ball E) := {p | ‖p.val‖=1}

private theorem rim_iff {p : Ball E} : p ∈ rim E ↔ P.glue p ∉ face P := by
  constructor
  · rintro h ⟨x,hx⟩
    have e : x.val = p := by
      by_contra ne
      exact (show ‖x.val.val‖ < 1 from x.property).ne (P.boundary _ _ hx ne).1
    exact (show ‖x.val.val‖ < 1 from x.property).ne (e ▸ h)
  · intro h
    by_contra ne
    exact h ⟨⟨p, lt_of_le_of_ne p.property ne⟩,rfl⟩

private theorem image_face {f : S.carrier ≃ₜ S.carrier} (hf : ∀ y ∉ face P, f y = y) :
    f '' face P = face P := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hn
    have eqx := f.injective (hf (f x) hn)
    exact hn (eqx.symm ▸ hx)
  · intro hy
    refine ⟨f.symm y,?_,f.apply_symm_apply _⟩
    by_contra hn
    have hh := hf (f.symm y) hn
    rw [f.apply_symm_apply] at hh
    exact hn (hh ▸ hy)

private theorem lift_rim {f : S.carrier ≃ₜ S.carrier} (hf : ∀ y ∉ face P, f y = y)
    (F : Ball E ≃ₜ Ball E) (over : ∀ p, P.glue (F p) = f (P.glue p)) :
    F '' rim E = rim E := by
  have iff' (y : S.carrier) : f y ∈ face P ↔ y ∈ face P := by
    calc
      _ ↔ f y ∈ f '' face P := by rw [image_face P hf]
      _ ↔ _ := f.injective.mem_set_image
  ext p
  obtain ⟨x,rfl⟩ := F.surjective p
  rw [F.injective.mem_set_image,rim_iff P,rim_iff P,over]
  exact (not_congr (iff' _)).symm

/-- Actual ambient mapping classes possessing a representative fixing the
filling graph pointwise. -/
def graphPointwiseClasses : Set (MappingClass S) :=
  {q | ∃ f : positive S, QuotientGroup.mk f = q ∧ ∀ y ∉ face P, f.val y = y}

/-- For a finite-fiber disk presentation with circular boundary, the actual
mapping classes represented by homeomorphisms fixing the graph pointwise
form a finite set. Three marked banks determine the boundary lift. -/
theorem finite_graphPointwise (fin : ∀ y, (P.glue ⁻¹' {y}).Finite)
    (B : C₁ ≃ₜ rim E) : (graphPointwiseClasses P).Finite := by
  classical
  let Q := graphPointwiseClasses P
  choose f fe fixed using (fun q : Q => q.property)
  choose k hk unique using fun q : Q => closed_lift P fin (f q).val (image_face P (fixed q))
  let D (q : Q) : rim E ≃ₜ rim E :=
    ((k q).image (rim E)).trans (Homeomorph.setCongr (lift_rim P (fixed q) _ (hk q)))
  let A (q : Q) := (B.trans (D q)).trans B.symm
  let π (z : C₁) := P.glue (B z).val
  have finπ (y) : (π ⁻¹' {y}).Finite := by
    change ((Subtype.val ∘ B) ⁻¹' (P.glue ⁻¹' {y})).Finite
    exact (fin y).preimage ((Subtype.val_injective.comp B.injective).injOn)
  have compat (q : Q) (z : C₁) : (B (A q z)).val = k q (B z).val :=
    congrArg Subtype.val (B.apply_symm_apply _)
  have over (q : Q) (z : C₁) : π (A q z) = π z := by
    change P.glue (B (A q z)).val = π z
    rw [compat,hk]
    exact fixed q _ ((rim_iff P).mp (B z).property)
  have rigid (q r : Q) (eq0 : A q 0 = A r 0) (eq1 : A q quarter = A r quarter)
      (eq2 : A q threeQuarters = A r threeQuarters) : A q = A r := by
    let a := (A q).trans (A r).symm
    have ov (z : C₁) : π (a z) = π z := by
      rw [← over r (a z)]
      exact ((congrArg π ((A r).apply_symm_apply _))).trans (over q z)
    have ha := three_marks π finπ a ov ((A r).symm_apply_eq.mpr eq0)
      ((A r).symm_apply_eq.mpr eq1) ((A r).symm_apply_eq.mpr eq2)
    ext z
    have e := congrArg (fun (b : C₁ ≃ₜ C₁) => A r (b z)) ha
    exact ((A r).apply_symm_apply _).symm.trans e
  let test (q : Q) : C₁ × C₁ × C₁ := (A q 0,A q quarter,A q threeQuarters)
  have test_inj : Injective test := by
    intro q r eqn
    have h := rigid q r (congrArg Prod.fst eqn) (congrArg (fun v => v.2.1) eqn)
      (congrArg (fun v => v.2.2) eqn)
    apply Subtype.ext
    apply class_determined_on_polygon_boundary P (b := k q)
    · exact ⟨f q,k q,fe q,fun p => (hk q p).symm,fun _ _ => rfl⟩
    · refine ⟨f r,k r,fe r,fun p => (hk r p).symm,?_⟩
      intro p hp
      obtain ⟨z,hz⟩ := B.surjective ⟨p,hp⟩
      have e := (compat r z).symm.trans ((h ▸ compat q z))
      simpa only [hz] using e
  have finiteRange : (range test).Finite :=  ((finπ (π 0)).prod ((finπ (π quarter)).prod (finπ (π threeQuarters)))).subset (by
    rintro _ ⟨q,rfl⟩
    exact ⟨over q 0,over q quarter,over q threeQuarters⟩)

  let _ := finiteRange.to_subtype
  exact Finite.of_injective (rangeFactorization test) (Subtype.coind_injective _ test_inj)

#print axioms finite_graphPointwise
end EmbeddedSurfaces.Geometry.Labels.PolygonLift
