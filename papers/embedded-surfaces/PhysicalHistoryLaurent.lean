import DiskSeedStart
import ActualHistoryAlexander
import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation

/-! One positive group Laurent module for each normalized geometric
exterior. Vertical and subsequent surgeries split it without a cover at any
intermediate vertex. -/
noncomputable section
open Function Set ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History.PhysicalLaurent
open Alexander RimIncidence Cutoff NormalUpdate RoofStep Amalgam
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
local notation "Λ" => LaurentPolynomial ℤ

def mark (q : S.carrier) (n : B.NormalizedAt q) : Marking (Exterior B q) where
  character := n.choose.toMonoidHom.comp Group.Abelianization.of
  meridian := Boundary.meridian B.tube.boundary q
  positive := n.choose_spec.1

theorem generated (q : S.carrier) (n : B.NormalizedAt q) : PositiveAbelianization.Generated (mark B q n) :=
  PositiveAbelianization.of_equiv _ n.choose n.choose_spec.1

def siteMark (A : Site S) : Marking (Loops _ (A.cutoff.normalCircle 1)) :=
  ⟨A.marking.toMonoidHom.comp Group.Abelianization.of,meridian A.cutoff.normalCircle 1,A.positive⟩

def move {q y : S.carrier} (n : B.NormalizedAt q) (n' : B.NormalizedAt y) (p : Path q y) :
    Carrier (mark B y n') ≃ₗ[Λ] Carrier (mark B q n) := by
  let e := rebase (p.map B.section.continuous)
  apply equivOfCharacterIso _ _ e
  exact DFunLike.congr_fun (PositiveAbelianization.unique_character (generated B y n')
    ((mark B q n).character.comp e.toMonoidHom)
    ((congrArg (mark B q n).character (VerticalMeridian.fiber_transport B.tube.boundary p)).trans (mark B q n).positive))

variable (A : Site S)
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "D" => B.tube
local notation "T" => A.framed
local notation "h" => B.aligned A
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian (s).normalCircle 1)
local notation "y" => entry c s 1
local notation "path" => Path.refl (y)
local notation "hq" => entry_access c s
local notation "E" => oldMark c s D h 1 path
local notation "N" => normalMark c s D T h 1 path hq

private def bank (n : B.NormalizedAt y) (n' : (B.next A).NormalizedAt y) :
    Carrier (mark (B.next A) y n') ≃ₗ[Λ] Carrier (mark B y n) × Carrier (siteMark A) := by
  let a₀ := mark B y n
  let a : Marking (OldGroup c s) := ⟨a₀.character.comp (E).toMonoidHom,oldMeridian c s,
    (congrArg a₀.character (VerticalMeridian.oldMark_meridian c s D h 1 path)).trans a₀.positive⟩
  let b := siteMark A
  let hc : Commute a.meridian (oldSlope c s) := old_commute c s
  let l' := Alexander.Rim.oldEdge a (oldSlope c s) hc
  let t := Alexander.Rim.marking a b (oldSlope c s) hc
  have leq (x) : (MulEquiv.refl _) (L x)=l' ((MulEquiv.refl _) x) := old_edge_powers c s x
  let j := diagramEquiv L R l' R (MulEquiv.refl _) (MulEquiv.refl _) (MulEquiv.refl _) leq (fun _ => rfl)
  have right (v : Loops _ ((s).normalCircle 1) × RimSurgery.Cyclic) :
      j (Amalgam.right L R v)=Amalgam.right l' R v := by
    change congrMap L R l' R (MulEquiv.refl _) (MulEquiv.refl _) (MulEquiv.refl _) leq (fun _=>rfl) (Amalgam.right L R v)=_
    unfold congrMap; rw [lift_right]; rfl
  let f := (N).trans j
  let ψ := t.character.comp j.toMonoidHom
  have hx := VerticalMeridian.successor_fiber c s D T h 1 path hq ψ
  have val : t.character (f (mark (B.next A) y n').meridian)=.ofAdd 1 := by
    apply hx.trans
    change t.character (j (Amalgam.right L R (b.meridian,1)))=_
    rw [right]
    exact (congrArg t.character (ConcreteRimStep.meridian_identification a b (MonoidHom.id _) (oldSlope c s) hc)).trans t.positive
  have same := PositiveAbelianization.unique_character (generated (B.next A) y n')
    (t.character.comp f.toMonoidHom) val
  let enter := equivOfCharacterIso (mark (B.next A) y n') t f (DFunLike.congr_fun same)
  let leave := equivOfCharacterIso a a₀ (E) (fun _ => rfl)
  exact enter.trans ((Paper.rimAlexander a b (oldSlope c s) hc (B.slope_null A y n a.character)).trans
    (leave.prodCongr (LinearEquiv.refl _ _)))

/-- The actual signed exterior-group module after a single replacement
splits at every basepoint. The only geometric input is normalization of
the initial embedded section. -/
def one (q : S.carrier) (n : B.NormalizedAt q) :
    Carrier (mark (B.next A) q (B.normalized_next A q n)) ≃ₗ[Λ] Carrier (mark B q n) × Carrier (siteMark A) := by
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let p := PathConnectedSpace.somePath q y
  let ny := B.normalized_rebase p n
  let n' := B.normalized_next A q n
  let ny' := (B.next A).normalized_rebase p n'
  exact (move (B.next A) n' ny' p).symm.trans ((bank B A ny ny').trans
    ((move B n ny p).prodCongr (LinearEquiv.refl _ _)))

/-- Product of ordinary Laurent modules of the sites in chronological order. -/
def additions : List (Site S) → ModuleCat.{0} Λ
  | [] => ModuleCat.of _ (Fin 0 → Λ)
  | a::as => ModuleCat.of _ (Carrier (siteMark a) × additions as)

def history (q : S.carrier) (n : B.NormalizedAt q) (as : List (Site S)) :
    Carrier (mark (B.perform as) q (B.normalized_history q as n)) ≃ₗ[Λ] Carrier (mark B q n) × additions as := by
  induction as generalizing B with
  | nil =>
    letI : Unique (additions ([] : List (Site S))) := by change Unique (Fin 0 → Λ); infer_instance
    exact LinearEquiv.prodUnique.symm
  | cons a as ih =>
    exact (ih (B.next a) (B.normalized_next a q n)).trans
      (((one B a q n).prodCongr (LinearEquiv.refl _ _)).trans (LinearEquiv.prodAssoc _ _ _ _))

/-- A finite chronological list of zero-module knot sites preserves the
group Laurent module. No covers or chart comparisons at intervening
surgeries are among the hypotheses. -/
def trivial_history (q : S.carrier) (n : B.NormalizedAt q) (as : List (Site S))
    (vanish : ∀ a∈as, Subsingleton (Carrier (siteMark a))) :
    Carrier (mark (B.perform as) q (B.normalized_history q as n)) ≃ₗ[Λ] Carrier (mark B q n) := by
  induction as generalizing B with
  | nil => exact LinearEquiv.refl _ _
  | cons a as ih =>
    letI : Subsingleton (Carrier (siteMark a)) := vanish a (by simp)
    letI : Unique (Carrier (siteMark a)) := uniqueOfSubsingleton 0
    exact (ih (B.next a) (B.normalized_next a q n) (fun j hj => vanish j (List.mem_cons_of_mem _ hj))).trans
      ((one B a q n).trans LinearEquiv.prodUnique)

end EmbeddedSurfaces.Geometry.Rim.History.PhysicalLaurent
#print axioms EmbeddedSurfaces.Geometry.Rim.History.PhysicalLaurent.one
#print axioms EmbeddedSurfaces.Geometry.Rim.History.PhysicalLaurent.trivial_history

#print axioms EmbeddedSurfaces.Geometry.Rim.History.PhysicalLaurent.history
