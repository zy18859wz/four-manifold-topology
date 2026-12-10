import SeedWallHomology
import EmbeddedSurfaces.Geometry.TubularExterior
import Mathlib.Topology.Homotopy.Lifting

/-! The restriction of a positive cyclic cover to the radius-one exterior.
The inclusion of the total spaces induces an equivalence on integral singular
homology respecting the actual positive deck transformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory
namespace EmbeddedSurfaces.Geometry.CompactExteriorAlexander
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
variable (T : ProductTube f)

-- The public tubular equivalence truncates its homotopy to a proposition.
-- Retain its explicit radial formula here to control the track on the exterior.
private theorem src (x : S × ℂ) : x ∈ T.chart.source := T.full ▸ mem_univ x
private theorem outside {s : S} {z : ℂ} (hz : z ≠ 0) : T.chart (s,z) ∉ range f := by
  rintro ⟨t,h⟩
  rw [← T.zero t] at h
  exact hz (congrArg Prod.snd (T.chart.injOn (src T _) (src T _) h)).symm

private theorem closed [CompactSpace S] [T2Space X] : IsClosed T.closedTube := by
  apply IsCompact.isClosed
  apply IsCompact.image _ T.continuous_chart
  exact isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1) |>.of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) (fun x hx => ⟨mem_univ _,by simpa [Metric.mem_closedBall] using hx⟩)

private def radial (t : unitInterval) (z : ℂ) := (1 + t.val * (max ‖z‖ 1 / ‖z‖ - 1)) • z

private theorem radial_ne (t : unitInterval) {z : ℂ} (hz : z ≠ 0) : radial t z ≠ 0 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : 1 ≤ max ‖z‖ 1 / ‖z‖ := (one_le_div hp).mpr (le_max_left ..)
  exact smul_ne_zero (show (1 : ℝ) + t.val * (max ‖z‖ 1 / ‖z‖ - 1) ≠ 0 by linarith [mul_nonneg t.property.1 (sub_nonneg.mpr h)]) hz

private theorem local_ne (x : OpenComplement f) (hx : x.val ∈ T.chart.target) : (T.chart.symm x.val).2 ≠ 0 := by
  intro h
  apply x.property
  refine ⟨(T.chart.symm x.val).1,?_⟩
  rw [← T.zero,← h]
  exact T.chart.right_inv hx

private def move (t : unitInterval) (x : OpenComplement f) : OpenComplement f := by
  classical
  exact if hx : x.val ∈ T.chart.target then
    ⟨T.chart ((T.chart.symm x.val).1,radial t (T.chart.symm x.val).2),outside T (radial_ne t (local_ne T x hx))⟩
    else x

private theorem move_chart (t : unitInterval) (x : OpenComplement f) (hx : x.val ∈ T.chart.target) :
    (move T t x).val = T.chart ((T.chart.symm x.val).1,radial t (T.chart.symm x.val).2) := by simp [move,hx]

private theorem move_cont [CompactSpace S] [T2Space X] :
    Continuous (fun u : unitInterval × OpenComplement f => move T u.1 u.2) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro u
  have cont : Continuous (fun u : unitInterval × OpenComplement f => u.2.val) := continuous_subtype_val.comp continuous_snd
  by_cases h : u.2.val ∈ T.chart.target
  · have e := (T.chart.symm.continuousOn.continuousAt (T.chart.open_target.mem_nhds h)).comp (x := u) cont.continuousAt
    have ne := norm_ne_zero_iff.mpr (local_ne T u.2 h)
    have hrad : ContinuousAt (fun x : unitInterval × OpenComplement f => radial x.1 (T.chart.symm x.2.val).2) u := by
      unfold radial
      exact (continuousAt_const.add ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
        (((e.snd.norm.max continuousAt_const).div e.snd.norm ne).sub continuousAt_const))).smul e.snd
    apply (T.continuous_chart.continuousAt.comp (e.fst.prodMk hrad)).congr_of_eventuallyEq
    filter_upwards [cont.continuousAt (T.chart.open_target.mem_nhds h)] with w hw
    exact move_chart T w.1 w.2 hw
  · have h' : u.2.val ∉ T.closedTube := by
      rintro ⟨x,_,he⟩
      exact h (he ▸ T.chart.map_source (src T x))
    apply cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [cont.continuousAt ((closed T).isOpen_compl.mem_nhds h')] with w hw
    exact congrArg Subtype.val (T.fixes_exterior w.1 w.2 (fun ⟨v,hv,he⟩ => hw ⟨v,(show ‖v.2‖ < 1 from hv).le,he⟩))

variable [CompactSpace S] [T2Space X]

omit [CompactSpace S] [T2Space X] in
private theorem move_zero (x : OpenComplement f) : move T 0 x = x := by
  apply Subtype.ext
  by_cases h : x.val ∈ T.chart.target
  · rw [move_chart T _ _ h]
    simpa [radial] using T.chart.right_inv h
  · simp [move,h]

variable {k : ℕ} {oS : Orientation k S} {oX : Orientation (k+2) X}
variable (P : MeridianCover f oS oX)

def baseSet : Set (OpenComplement f) := {x | x.val ∈ T.exterior}

abbrev Total := ↥(P.projection ⁻¹' baseSet T)

def baseEquiv : baseSet T ≃ₜ T.exterior where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨T.includeExterior x,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := T.includeExterior.continuous.subtype_mk _

def projection : Total T P → T.exterior :=
  baseEquiv T ∘ (baseSet T).restrictPreimage P.projection

omit [CompactSpace S] [T2Space X] in
theorem covering : IsCoveringMap (projection T P) :=
  (P.covering.restrictPreimage (baseSet T)).homeomorph_comp (baseEquiv T)

omit [CompactSpace S] [T2Space X] in
theorem onto : Surjective (projection T P) := by
  intro x
  obtain ⟨z,hz⟩ := P.onto (T.includeExterior x)
  exact ⟨⟨z,by change (P.projection z).val ∈ T.exterior; rw [hz]; exact x.property⟩,
    Subtype.ext (congrArg (Subtype.val : OpenComplement f → X) hz)⟩

def inclusion : C(Total T P,P.total) := ⟨Subtype.val, continuous_subtype_val⟩

private def baseMotion : C(unitInterval × P.total, OpenComplement f) :=
  ⟨fun z => move T z.1 (P.projection z.2),
   (move_cont T).comp (continuous_fst.prodMk (P.covering.continuous.comp continuous_snd))⟩

private def lifted : C(unitInterval × P.total,P.total) :=
  P.covering.liftHomotopy (baseMotion T P) (.id _) (fun _ => move_zero T _)

private theorem starts (z : P.total) : lifted T P (0,z) = z :=
  P.covering.liftHomotopy_zero ..

private theorem projects (t : unitInterval) (z : P.total) :
    P.projection (lifted T P (t,z)) = move T t (P.projection z) :=
  congrFun (P.covering.liftHomotopy_lifts (baseMotion T P) (.id _) (fun _ => move_zero T _)) (t,z)

private theorem fixed (z : Total T P) (t : unitInterval) : lifted T P (t,z.val) = z.val := by
  refine (P.covering.const_of_comp
    (g := fun t : unitInterval => lifted T P (t,z.val))
    ((lifted T P).continuous.comp (continuous_id.prodMk continuous_const)) ?_ t 0).trans (starts T P _)
  intro a b
  rw [projects,projects]
  exact (T.fixes_exterior a _ z.property).trans (T.fixes_exterior b _ z.property).symm

private theorem endpoint_mem (z : P.total) : P.projection (lifted T P (1,z)) ∈ baseSet T := by
  change (P.projection (lifted T P (1,z))).val ∈ T.exterior
  rw [projects]
  exact (T.retract (P.projection z)).property

def retract : C(P.total,Total T P) where
  toFun z := ⟨lifted T P (1,z),endpoint_mem T P z⟩
  continuous_toFun := ((lifted T P).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem retract_inclusion (z : Total T P) : retract T P (inclusion T P z) = z :=
  Subtype.ext (fixed T P z 1)

instance : PathConnectedSpace (Total T P) :=
  (show Surjective (retract T P) from fun z => ⟨z.val, retract_inclusion T P z⟩).pathConnectedSpace
    (retract T P).continuous

def equivalence : ContinuousMap.HomotopyEquiv (Total T P) P.total where
  toFun := inclusion T P
  invFun := retract T P
  left_inv := by
    suffices (retract T P).comp (inclusion T P) = ContinuousMap.id _ by rw [this]
    exact ContinuousMap.ext (retract_inclusion T P)
  right_inv := by
    symm
    exact ⟨{ toContinuousMap := lifted T P
             map_zero_left := starts T P
             map_one_left := fun _ => rfl }⟩

/-- Restriction is functorial on all deck transformations. -/
def restrictDeck : deck P.projection →* (Total T P ≃ₜ Total T P) where
  toFun h := h.val.subtype (p := fun z => P.projection z ∈ baseSet T)
    (q := fun z => P.projection z ∈ baseSet T) (fun z => by
      rw [show P.projection (h.val z) = P.projection z from congrFun h.property z])
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

def generator : deck (projection T P) :=
  ⟨restrictDeck T P P.generator,funext fun z => Subtype.ext
    (congrArg (Subtype.val : OpenComplement f → X) (congrFun P.generator.property z.val))⟩

theorem retract_deck (d : deck P.projection) (z : P.total) :
    retract T P (d.val z) = restrictDeck T P d (retract T P z) := by
  apply Subtype.ext
  have ee := P.covering.eq_of_comp_eq
    (g₁ := fun t : unitInterval => lifted T P (t,d.val z))
    (g₂ := fun t : unitInterval => d.val (lifted T P (t,z)))
    ((lifted T P).continuous.comp (continuous_id.prodMk continuous_const))
    (d.val.continuous.comp ((lifted T P).continuous.comp (continuous_id.prodMk continuous_const)))
    (by
      funext t
      change P.projection (lifted T P (t,d.val z)) = P.projection (d.val (lifted T P (t,z)))
      rw [show P.projection (d.val (lifted T P (t,z))) = _ from congrFun d.property _,projects,projects]
      rw [show P.projection (d.val z) = P.projection z from congrFun d.property z])
    (0 : unitInterval) ((starts T P _).trans (congrArg d.val (starts T P z)).symm)
  exact congrFun ee 1

/-- Retracting the specified positive lift produces a lift in the restricted
cover of the retracted meridian with the same positive generator at its endpoint. -/
theorem positive_lift :
    (∀ t, projection T P (retract T P (P.lift t)) = T.retract (P.projection (P.lift t))) ∧
    retract T P (P.lift 1) = (generator T P).val (retract T P (P.lift 0)) := by
  constructor
  · intro t
    exact Subtype.ext (congrArg (Subtype.val : OpenComplement f → X) (projects T P 1 _))
  · rw [P.endpoint]
    exact retract_deck T P P.generator _

omit [CompactSpace S] [T2Space X] in
theorem fibers (a b : Total T P) (h : projection T P a = projection T P b) :
    ∃! n : ℤ, ((generator T P).val ^ n) a = b := by
  have heq : P.projection a.val = P.projection b.val := Subtype.ext (congrArg (Subtype.val : T.exterior → X) h)
  obtain ⟨n,hn,hu⟩ := P.fibers _ _ heq
  have powers (m : ℤ) : (((generator T P).val ^ m) a).val = (P.generator.val ^ m) a.val := by
    change (((restrictDeck T P P.generator ^ m) a).val) = _
    rw [← map_zpow]
    rfl
  exact ⟨n,Subtype.ext ((powers n).trans hn),fun m hm =>
    hu m ((powers m).symm.trans (congrArg Subtype.val hm))⟩

def deckAction : Homology 1 (Total T P) ≃+ Homology 1 (Total T P) :=
  ((integralHomology 1).mapIso (TopCat.isoOfHomeo (generator T P).val)).toLinearEquiv.toAddEquiv

def AlexanderModule := (Homology 1 (Total T P) : Type)
instance : AddCommGroup (AlexanderModule T P) := inferInstanceAs (AddCommGroup (Homology 1 (Total T P)))
instance : Module (LaurentPolynomial ℤ) (AlexanderModule T P) := LaurentAction.moduleOf (deckAction T P)

/-- Integral singular H₁ of the exterior cover with its restricted positive deck action. -/
def comparison : AlexanderModule T P ≃ₗ[LaurentPolynomial ℤ] P.AlexanderModule := by
  let i := TopCat.ofHom (inclusion T P)
  let p := TopCat.isoOfHomeo (X := TopCat.of (Total T P)) (Y := TopCat.of (Total T P))
    (generator T P).val
  let q := TopCat.isoOfHomeo (X := TopCat.of P.total) (Y := TopCat.of P.total) P.generator.val
  have square : p.hom ≫ i = i ≫ q.hom := rfl
  apply LaurentAction.linearEquivOfIntertwines (deckAction T P) P.deckAction
    (Seed.WallHomology.homotopyIso (equivalence T P) 1).toLinearEquiv.toAddEquiv
  intro a
  change (integralHomology 1).map i ((integralHomology 1).map p.hom a) =
    (integralHomology 1).map q.hom ((integralHomology 1).map i a)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← (integralHomology 1).map_comp, ← (integralHomology 1).map_comp, square]

theorem comparison_apply (a : AlexanderModule T P) :
    comparison T P a = (integralHomology 1).map (TopCat.ofHom (inclusion T P)) a := rfl

#print axioms covering
#print axioms onto
#print axioms comparison_apply
#print axioms equivalence
#print axioms retract_deck
#print axioms positive_lift
#print axioms fibers
#print axioms comparison
end EmbeddedSurfaces.Geometry.CompactExteriorAlexander
