import ArcMarkedCompact
import ArcMarkedLinked

/-! Transfer from the conventional marked compact-surface pair.  The
homeomorphism and its values on three real parametrized paths are the
only change-of-coordinates data. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence Seed ProductMarking PageBoundary SurgerySpan RecognizedTower
variable {S : ClosedOriented 2} (A : Site S)
abbrev compactCut := AnnularCut.Compact.body A.cylinder A.cutoff.d

private theorem bank_mem (b : Bool) (z : Circle) :
    A.cylinder (z,ArcMarkedBanks.height A.cutoff.d b)∈compactCut A := by
  rintro ⟨p,hp,e⟩
  have eqn : p.2=ArcMarkedBanks.height A.cutoff.d b := congrArg Prod.snd (A.cylinder_open.injective e)
  have h:=hp.2
  rw [eqn] at h
  cases b <;> simp only [ArcMarkedBanks.height,Bool.false_eq_true,ite_false,ite_true] at h
  · linarith [h.1]
  · exact h.2.false

def bank (b : Bool) : compactCut A := ⟨_,bank_mem A b 1⟩
def compactLap (b : Bool) : Path (bank A b) (bank A b) :=
  Cutoff.turn.map ((A.cylinder.continuous.comp (continuous_id.prodMk (continuous_const (y:=ArcMarkedBanks.height A.cutoff.d b)))).subtype_mk (bank_mem A b))

variable (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (a : Path (bank A false) (bank A true)) {r : ℕ}
local notation "inc" => AnnularCut.Compact.inclusion A.cylinder A.cutoff.d
local notation "ret" => AnnularCut.Compact.retract A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le

def openSpan : Span A conn := a.map (inc).continuous

theorem retract_span (t : unitInterval) : (ret) (openSpan A conn a t)=a t :=
  AnnularCut.Compact.retract_fixed A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le (a t)

theorem retract_lap (b : Bool) (t : unitInterval) : (ret) (lap A conn b t)=compactLap A b t := by
  have same : lap A conn b t=(inc) (compactLap A b t) := by cases b <;> exact Subtype.ext rfl
  rw [same]
  exact AnnularCut.Compact.retract_fixed A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le _

/-- A homeomorphism of the actual compact cut surface to the genus-r
two-boundary polygon model carrying the oriented bank circles and chosen
proper arc to the polygonal markings. The equations use actual points. -/
structure PolygonHomeomorphism (r : ℕ) where
  map : compactCut A ≃ₜ Page (2*r+1)
  first : ∀ t,map (compactLap A false t)=OddBoundaryWord.lap r t
  second : ∀ t,map (compactLap A true t)=mainLap r t
  access : ∀ t,map (a t)=(OddAccess.beta r).symm t

def eqArrow {Y : Type} [TopologicalSpace Y] {x y : Y} (h : x=y) : Arrow x y := h ▸ .refl x
theorem pathValues {Y : Type} [TopologicalSpace Y] {a₀ a₁ b₀ b₁ : Y}
    (p : Path a₀ a₁) (q : Path b₀ b₁) (h₀ : b₀=a₀) (h₁ : b₁=a₁) (h : ∀t,p t=q t) :
    eqArrow h₀ ▷ .mk p ▷ (eqArrow h₁).symm=.mk q := by
  subst b₀; subst b₁
  have e : p=q:=Path.ext (funext h)
  subst q
  simp [eqArrow]

variable {A a} (M : PolygonHomeomorphism A a r)
private def polygonMap := (AnnularCut.Compact.equivalence A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le).trans M.map.toHomotopyEquiv

/-- A pointwise marked change of compact-surface coordinates supplies
the homotopy comparison for the open cut used by van Kampen. -/
def PolygonHomeomorphism.comparison : Comparison A conn (openSpan A conn a) r := by
  let F:=polygonMap M
  have first (t : unitInterval) : F (lap A conn false t)=OddBoundaryWord.lap r t := by
    change M.map ((ret) (lap A conn false t))=_
    rw [retract_lap]; exact M.first t
  have second (t : unitInterval) : F (lap A conn true t)=mainLap r t := by
    change M.map ((ret) (lap A conn true t))=_
    rw [retract_lap]; exact M.second t
  have a₀ (t : unitInterval) : F (openSpan A conn a t)=(OddAccess.beta r).symm t := by
    change M.map ((ret) (openSpan A conn a t))=_
    rw [retract_span];exact M.access t
  have en : (OddAccess.q₂ r).val=F ((A.nativeCover conn).center) := by
    exact (OddBoundaryWord.lap r).source.symm.trans ((first 0).symm.trans (congrArg F (lap A conn false).source))
  have ep : south (2*r+1)=F (tip A conn) :=
    (mainLap r).source.symm.trans ((second 0).symm.trans (congrArg F (lap A conn true).source))
  refine ⟨F,eqArrow en,eqArrow ep,?_,?_,?_⟩
  · have h:=pathValues ((openSpan A conn a).map F.continuous) (OddAccess.beta r).symm en ep a₀
    let x:=eqArrow en
    let y:=eqArrow ep
    let l : Arrow _ _ := (.mk (openSpan A conn a) : Arrow _ _).map F.toFun
    let b : Arrow _ _ := .mk (OddAccess.beta r)
    change x ▷ l ▷ y.symm=b.symm at h
    change (b ▷ x) ▷ l=y
    calc
      _ = (b ▷ (x ▷ l ▷ y.symm)) ▷ y := by simp [Path.Homotopic.Quotient.trans_assoc]
      _ = y := by rw [h]; simp
  · exact pathValues ((lap A conn false).map F.continuous) _ en en first
  · exact pathValues ((lap A conn true).map F.continuous) _ ep ep second

def PolygonHomeomorphism.intrinsic (hr : r≠0) (ess : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    IntrinsicCut A := (M.comparison conn).intrinsic hr ess

theorem PolygonHomeomorphism.stable (hr : r≠0) (ess : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    (M.intrinsic conn hr ess).cut.crossing=(circuit A conn (openSpan A conn a))⁻¹ :=
  (M.comparison conn).stable hr ess

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.comparison
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.intrinsic
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.stable
