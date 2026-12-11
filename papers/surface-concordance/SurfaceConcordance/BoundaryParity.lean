import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Boundary parity in the usual surface presentations. All loop classes below
belong to the actual fundamental group and act by monodromy of the supplied
cover. A presentation relation is input, not the resulting parity. -/
noncomputable section
namespace SurfaceConcordance.BoundaryParity

open Multiplicative
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def parity (g : Equiv.Perm (Fin 2)) : ZMod 2 :=
  if g 0 = 0 then 0 else 1

private theorem parity_mul (g h : Equiv.Perm (Fin 2)) :
    parity (g*h) = parity g + parity h := by
  have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have gz := cases₂ (g 0)
  have go := cases₂ (g 1)
  have hz := cases₂ (h 0)
  have gne : g 0 ≠ g 1 := g.injective.ne (by decide)
  rcases gz with gz | gz <;> rcases go with go | go <;> rcases hz with hz | hz <;>
    simp_all [parity, Equiv.Perm.mul_apply]
  all_goals decide

private def permParity : Equiv.Perm (Fin 2) →* Multiplicative (ZMod 2) where
  toFun g := ofAdd (parity g)
  map_one' := rfl
  map_mul' g h := congrArg ofAdd (parity_mul g h)

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
variable (hc : IsCoveringMap p) (b : B) (sheets : (p ⁻¹' {b}) ≃ Fin 2)

/-- Multiplicative notation in the codomain expresses addition modulo two. -/
def character : FundamentalGroup B b →* Multiplicative (ZMod 2) :=
  permParity.comp (sheets.permCongrHom.toMonoidHom.comp (hc.monodromyPerm b))

/-- A based loop whose lift beginning at sheet zero returns on the other sheet. -/
def changesSheet (g : FundamentalGroup B b) : Prop :=
  hc.monodromy g.asHom (sheets.symm 0) ≠ sheets.symm 0

theorem character_apply (g : FundamentalGroup B b) :
    (character hc b sheets g).toAdd =
      if changesSheet hc b sheets g then (1 : ZMod 2) else 0 := by
  classical
  change (if sheets (hc.monodromy g.asHom (sheets.symm 0)) = 0 then 0 else 1) = _
  by_cases h : hc.monodromy g.asHom (sheets.symm 0) = sheets.symm 0
  · simp [changesSheet, h]
  · have hn : sheets (hc.monodromy g.asHom (sheets.symm 0)) ≠ 0 :=
      fun he => h ((sheets.eq_symm_apply).mpr he)
    simp [changesSheet,h,hn]

private theorem toAdd_prod (loops : List (FundamentalGroup B b)) :
    (character hc b sheets loops.prod).toAdd =
      ((loops.countP (fun l => decide (sheets (hc.monodromy l.asHom (sheets.symm 0)) ≠ 0))) : ZMod 2) := by
  classical
  induction loops with
  | nil => simp
  | cons g gs ih =>
    rw [List.prod_cons, map_mul, toAdd_mul, character_apply, ih, List.countP_cons]
    by_cases h : hc.monodromy g.asHom (sheets.symm 0) = sheets.symm 0
    · simp [changesSheet,h]
    · have hn : sheets (hc.monodromy g.asHom (sheets.symm 0)) ≠ 0 :=
        fun he => h ((sheets.eq_symm_apply).mpr he)
      simp [changesSheet,h,hn,add_comm]

/-- Transport to the basepoint does not change the sheet-exchange test. -/
theorem changesSheet_based_loop {y : B} (a : Path.Homotopic.Quotient b y)
    (g : FundamentalGroup B y) :
    changesSheet hc b sheets (.fromPath ((a.trans g.asHom).trans a.symm)) ↔
    hc.monodromy g.asHom (hc.monodromy a (sheets.symm 0)) ≠ hc.monodromy a (sheets.symm 0) := by
  let z := sheets.symm 0
  change hc.monodromy ((a.trans g.asHom).trans a.symm) z ≠ z ↔ _
  have back : hc.monodromy a.symm (hc.monodromy a z) = z := by
    rw [← hc.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hc.monodromy_refl]
    rfl
  rw [hc.monodromy_trans_apply,hc.monodromy_trans_apply]
  apply not_congr
  conv_lhs => rhs; rw [← back]
  exact (hc.monodromy_bijective a.symm).injective.eq_iff

private theorem joined_of_class {x y : E} (a : Path.Homotopic.Quotient x y) : Joined x y := by
  obtain ⟨a⟩ := a
  exact ⟨a⟩

theorem pathConnected_iff_exists_change [PathConnectedSpace B] :
    PathConnectedSpace E ↔ ∃ g, changesSheet hc b sheets g := by
  let z₀ := sheets.symm 0
  let z₁ := sheets.symm 1
  have hne : z₁ ≠ z₀ := sheets.symm.injective.ne (by decide)
  constructor
  · intro hE
    let d := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z₀.val z₁.val)
    let g := (d.map ⟨p,hc.continuous⟩).cast z₀.property.symm z₁.property.symm
    refine ⟨.fromPath g, ?_⟩
    change hc.monodromy g z₀ ≠ z₀
    have ret : hc.monodromy g z₀ = z₁ :=
      hc.monodromy_eq_of_map_eq d (by
        exact ((Path.Homotopic.Quotient.cast_cast _ z₀.property.symm z₁.property.symm
          z₀.property z₁.property).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm)
    exact ret ▸ hne
  · rintro ⟨g,hg⟩
    have fiberCases (z : p ⁻¹' {b}) : z = z₀ ∨ z = z₁ := by
      have d : sheets z = 0 ∨ sheets z = 1 := by have := (sheets z).isLt; omega
      exact d.imp sheets.eq_symm_apply.mpr sheets.eq_symm_apply.mpr
    have ret := (fiberCases (hc.monodromy g.asHom z₀)).resolve_left hg
    have link : Joined z₀.val z₁.val :=
      (congrArg Subtype.val ret) ▸ joined_of_class (hc.liftPathQuotient g.asHom z₀)
    have joinTo (x : E) : Joined x z₀.val := by
      let a := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p x) b)
      let y := hc.monodromy a ⟨x,rfl⟩
      have j : Joined x y.val := joined_of_class (hc.liftPathQuotient a ⟨x,rfl⟩)
      rcases fiberCases y with h | h
      · exact (congrArg Subtype.val h) ▸ j
      · exact ((show Joined x z₁.val from (congrArg Subtype.val h) ▸ j)).trans link.symm
    exact ⟨⟨z₀.val⟩, fun x y => (joinTo x).trans (joinTo y).symm⟩

/-- For a cyclic base, testing its generator suffices. -/
theorem pathConnected_iff_generator_changes [PathConnectedSpace B] (meridian : FundamentalGroup B b)
    (gen : ∀ g : FundamentalGroup B b, ∃ n : ℤ, meridian ^ n = g) :
    PathConnectedSpace E ↔ changesSheet hc b sheets meridian := by
  rw [pathConnected_iff_exists_change hc b sheets]
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨g,hg⟩
  by_contra hn
  have hz : character hc b sheets meridian = 1 := Multiplicative.toAdd.injective <| by
    simp [character_apply, hn]
  obtain ⟨n,rfl⟩ := gen g
  have hp : character hc b sheets (meridian ^ n) = 1 := by simp [hz]
  have eq := congrArg Multiplicative.toAdd hp
  rw [character_apply, ite_eq_left hg] at eq
  exact one_ne_zero eq

/-- For the real circle, use a loop going exactly once round at the stated basepoint.
The winding number supplies the generator theorem rather than an extra premise. -/
theorem circle_pathConnected_iff {Y : Type*} [TopologicalSpace Y]
    {q : Y → AddCircle (1 : ℝ)} (cover : IsCoveringMap q) (x : ℝ)
    (s : (q ⁻¹' {(x : AddCircle (1 : ℝ))}) ≃ Fin 2) :
    PathConnectedSpace Y ↔
      changesSheet cover (x : AddCircle (1 : ℝ)) s
        (.fromPath ⟦AddCircle.zsmulLoop (1 : ℝ) x 1⟧) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b' : AddCircle (1 : ℝ) := x
  let m : FundamentalGroup _ b' := .fromPath ⟦AddCircle.zsmulLoop (1 : ℝ) x 1⟧
  apply pathConnected_iff_generator_changes
  intro g
  refine ⟨AddCircle.windingNumber g, (AddCircle.windingNumberIso b').injective ?_⟩
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  change AddCircle.windingNumber g • AddCircle.windingNumber m = AddCircle.windingNumber g
  rw [show AddCircle.windingNumber m = 1 from AddCircle.windingNumber_zsmulLoop x 1]
  simp

/-- Connectedness of the full covering circle space is equivalent to exchange
by going once round the base. The local path-connectivity argument is also
used for the restriction of the ordering covering in CrossedSphere. -/
theorem circle_connected_iff {Y : Type*} [TopologicalSpace Y]
    {q : Y → AddCircle (1 : ℝ)} (cover : IsCoveringMap q) (x : ℝ)
    (s : (q ⁻¹' {(x : AddCircle (1 : ℝ))}) ≃ Fin 2) :
    ConnectedSpace Y ↔ changesSheet cover (x : AddCircle (1 : ℝ)) s
      (.fromPath ⟦AddCircle.zsmulLoop (1 : ℝ) x 1⟧) := by
  have : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.isQuotientMap_mk _).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Y := by
    refine ⟨fun y => ?_⟩
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨chart, hy, _⟩ := cover.isLocalHomeomorph y
    let z : chart.source := ⟨y,hy⟩
    let := chart.isOpenEmbedding_restrict.locallyPathConnectedSpace
    obtain ⟨V, hV, sub⟩ := (isOpen_isPathConnected_basis z).mem_iff.mp
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    exact ⟨Subtype.val '' V,
      (chart.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hV.1).mem_nhds ⟨z,hV.2.1,rfl⟩,
      hV.2.2.image continuous_subtype_val, Set.image_subset_iff.mpr sub⟩
  exact pathConnectedSpace_iff_connectedSpace.symm.trans (circle_pathConnected_iff cover x s)

/-- Number of changing loops, retaining repeated boundary classes. -/
def numberChanging (loops : List (FundamentalGroup B b)) : ℕ :=
  loops.countP fun l => decide (sheets (hc.monodromy l.asHom (sheets.symm 0)) ≠ 0)

private theorem trivial_commutators (handles : List (FundamentalGroup B b × FundamentalGroup B b)) :
    character hc b sheets ((handles.map fun t => t.1 * t.2 * t.1⁻¹ * t.2⁻¹).prod) = 1 := by
  induction handles with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
    simp only [map_mul, map_inv]
    rw [mul_comm (character hc b sheets g.1) (character hc b sheets g.2)]
    simp

private theorem trivial_squares (crosscaps : List (FundamentalGroup B b)) :
    character hc b sheets ((crosscaps.map fun x => x ^ 2).prod) = 1 := by
  have sq (x : Multiplicative (ZMod 2)) : x ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    simp [pow_two, ZModModule.add_self]
  induction crosscaps with
  | nil => simp
  | cons g gs ih => simp [ih,sq]

/-- Orientable surface relation: the product of commutators of the handles
followed by the based boundary loop classes is the identity. -/
theorem orientable_boundary_even (handles : List (FundamentalGroup B b × FundamentalGroup B b))
    (boundary : List (FundamentalGroup B b))
    (rel : (handles.map fun t => t.1 * t.2 * t.1⁻¹ * t.2⁻¹).prod * boundary.prod = 1) :
    2 ∣ numberChanging hc b sheets boundary := by
  have eq := congrArg (character hc b sheets) rel
  rw [map_mul, trivial_commutators, one_mul, map_one] at eq
  have zer := congrArg Multiplicative.toAdd eq
  rw [toAdd_prod] at zer
  exact (ZMod.natCast_eq_zero_iff ..).mp zer

/-- Nonorientable surface relation: crosscap squares replace commutators. -/
theorem nonorientable_boundary_even (crosscaps boundary : List (FundamentalGroup B b))
    (rel : (crosscaps.map fun x => x ^ 2).prod * boundary.prod = 1) :
    2 ∣ numberChanging hc b sheets boundary := by
  have eq := congrArg (character hc b sheets) rel
  rw [map_mul, trivial_squares, one_mul, map_one] at eq
  have zer := congrArg Multiplicative.toAdd eq
  rw [toAdd_prod] at zer
  exact (ZMod.natCast_eq_zero_iff ..).mp zer

/-- Splitting the listed boundaries into two ends gives equality of their
modulo-two counts, for either of the two surface relators. -/
theorem boundary_parities_equal (incoming outgoing : List (FundamentalGroup B b))
    (rel :
      (∃ handles : List (FundamentalGroup B b × FundamentalGroup B b),
        (handles.map fun t => t.1 * t.2 * t.1⁻¹ * t.2⁻¹).prod * (incoming ++ outgoing).prod = 1) ∨
      (∃ crosscaps : List (FundamentalGroup B b),
        (crosscaps.map fun x => x ^ 2).prod * (incoming ++ outgoing).prod = 1)) :
    (numberChanging hc b sheets incoming : ZMod 2) = (numberChanging hc b sheets outgoing : ZMod 2) := by
  have h : 2 ∣ numberChanging hc b sheets (incoming ++ outgoing) := by
    rcases rel with ⟨handles,h⟩ | ⟨crosscaps,h⟩
    · exact orientable_boundary_even hc b sheets handles _ h
    · exact nonorientable_boundary_even hc b sheets crosscaps _ h
  have add : numberChanging hc b sheets (incoming ++ outgoing) =
      numberChanging hc b sheets incoming + numberChanging hc b sheets outgoing := List.countP_append
  rw [add] at h
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  change _ % 2 = _ % 2
  omega

end SurfaceConcordance.BoundaryParity
