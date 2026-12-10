import IXSilverQuotient
import IXHyperProjective

/-! The classical existential geometric witness in Silver–Whitten, as a
torsion-free properly discontinuous deck subgroup of PSL₂(ℂ). -/
set_option linter.style.haveILetI false
noncomputable section
open Function Set MeasureTheory
open scoped ENNReal MatrixGroups Pointwise
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian SeifertGeometry

/-- Any properly discontinuous group of transformations of upper half-space
is countable: the orbit of one point meets an exhaustion by compact sets. -/
theorem countable_of_proper {G : Type} [Group G] (r : G →* (Upper ≃ₜ Upper))
    (proper : letI := Kleinian.action r; ProperlyDiscontinuousSMul G Upper) : Countable G := by
  letI := Kleinian.action r
  let : ProperlyDiscontinuousSMul G Upper := proper
  let : LocallyCompactSpace Upper := HyperJacobian.open_half.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C,hc,cover⟩ := SigmaCompactSpace.exists_compact_covering (X:=Upper)
  let p : Upper := ⟨fun _ => 1,one_pos⟩
  have visits (n : ℕ) : {g : G | g • p ∈ C n}.Finite := by
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ:=G) (isCompact_singleton (x:=p)) (hc n)).subset
    intro g h
    exact ⟨g • p,⟨p,mem_singleton _,rfl⟩,h⟩
  apply countable_univ_iff.mp
  apply (countable_iUnion (fun n => (visits n).countable)).mono
  intro g _
  have h : g • p ∈ ⋃ n, C n := cover ▸ mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨n,hn⟩

/-- A torsion-free properly discontinuous group acts freely, since a
point stabilizer is finite. -/
theorem free_of_proper {G : Type} [Group G] [IsMulTorsionFree G] (r : G →* (Upper ≃ₜ Upper))
    (proper : letI := Kleinian.action r; ProperlyDiscontinuousSMul G Upper)
    (g : G) (p : Upper) (h : r g p=p) : g=1 := by
  letI := Kleinian.action r
  let : ProperlyDiscontinuousSMul G Upper := proper
  let T := MulAction.stabilizer G p
  let : Finite T := (ProperlyDiscontinuousSMul.finite_stabilizer p).to_subtype
  exact (isOfFinOrder_iff_eq_one g).mp (T.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g,h⟩ : T)))

/-- Proper discontinuity of the actual subgroup action. -/
def ProperDeck (M : ProjectiveChart) (Γ : Subgroup PSL(2,ℂ)) : Prop :=
  letI := Kleinian.action (M.subgroupAction Γ)
  ProperlyDiscontinuousSMul Γ Upper

/-- Ordinary hyperbolic quotient witness. Its volume is given by a concrete
fundamental region of the projective subgroup in the actual height⁻³
measure. The finite threshold on the real volume forces finite, strictly
positive extended volume. -/
def RegionAbove (M : ProjectiveChart) (Γ : Subgroup PSL(2,ℂ)) (n : ℕ) : Prop :=
  letI := Kleinian.action (M.subgroupAction Γ)
  ∃ s : Set Upper, IsFundamentalDomain Γ s hyperbolicVolume ∧
    (n:ℝ)<(hyperbolicVolume s).toReal

/-- Package the geometric group only after proving countability, freeness,
preservation of the hyperbolic density and the actual covolume bound. -/
theorem lattice_of_region (M : ProjectiveChart) (Γ : Subgroup PSL(2,ℂ))
    (tf : IsMulTorsionFree Γ) (proper : ProperDeck M Γ) {n : ℕ} (above : RegionAbove M Γ n) :
    ∃ A : Kleinian.Lattice Γ, A.rho=M.subgroupAction Γ ∧ (n:ℝ)<(coVolume A.rho).toReal := by
  let r := M.subgroupAction Γ
  have metric (g : Γ) : (∀ p q, coshDistance (r g p) (r g q)=coshDistance p q) ∧ IsPositive (r g) := by
    have h : r g ∈ range M.act := ⟨g.val,rfl⟩
    rwa [M.onto] at h
  have measure (g : Γ) : MeasurePreserving (r g) hyperbolicVolume hyperbolicVolume :=
    volume_of_isometry _ (metric g).1
  letI := Kleinian.action r
  let : Countable Γ := countable_of_proper r proper
  let : IsMulTorsionFree Γ := tf
  let : ProperlyDiscontinuousSMul Γ Upper := proper
  let : MeasurableConstSMul Γ Upper := ⟨fun g => (r g).continuous.measurable⟩
  let : SMulInvariantMeasure Γ Upper hyperbolicVolume :=
    ⟨fun g _ h => (measure g).measure_preimage h.nullMeasurableSet⟩
  obtain ⟨s,hs,hvol⟩ := above
  have value : coVolume r=hyperbolicVolume s := hs.covolume_eq_volume _
  have big : (n:ℝ)<(coVolume r).toReal := value ▸ hvol
  have pos : 0<(coVolume r).toReal := (Nat.cast_nonneg n).trans_lt big
  have test : 0<coVolume r ∧ coVolume r<⊤ := ENNReal.toReal_pos_iff.mp pos
  let A : Kleinian.Lattice Γ :=
    { rho := r
      countable := inferInstance
      torsionFree := tf
      isometry := fun g => (metric g).1
      oriented := fun g => (metric g).2
      preserves := measure
      free := free_of_proper r proper
      proper := fun C hc => (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ:=Γ) hc hc).subset (by
        rintro g ⟨x,xC,hx⟩
        exact ⟨r g x,⟨x,xC,rfl⟩,hx⟩)
      hasDomain := hs.hasFundamentalDomain _
      positive := test.1
      finite := test.2.ne }
  exact ⟨A,rfl,big⟩

/-- Silver–Whitten stated using one torsion-free projective deck subgroup,
a quotient of hyperbolic space, and a large-volume fundamental region. -/
def ProjectiveRealization (M : ProjectiveChart) : Prop :=
  ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot) (Γ : Subgroup PSL(2,ℂ)),
    IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ OpenComplement L.val) ∧ RegionAbove M Γ n ∧
      ∃ (u : Meridian L) (v : Meridian K), u.Primitive ∧ v.Primitive ∧
        Nonempty (Invariant u ≃ₗ[LaurentPolynomial ℤ] Invariant v)

theorem quotient_of_projective (M : ProjectiveChart) (input : ProjectiveRealization M) :
    QuotientRealization := by
  intro K n
  obtain ⟨L,Γ,tf,proper,E,region,marks⟩ := input K n
  obtain ⟨A,ha,big⟩ := lattice_of_region M Γ tf proper region
  exact ⟨L,Γ,inferInstance,A,ha ▸ E,big,marks⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.countable_of_proper
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.free_of_proper
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.lattice_of_region
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.ProjectiveRealization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.quotient_of_projective
