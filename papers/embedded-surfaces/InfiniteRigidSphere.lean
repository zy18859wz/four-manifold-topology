import PhysicalLabelDifference
import ForeignParitySeed
import PositionedSpectrum

/-! An infinite family of smooth oriented embedded surfaces in the standard
four-sphere from the local framed knot supply and the ordinary surface inputs. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Rim.KnotAbelianization Labels RecognizedTower RimIncidence
variable {S : ClosedOriented 2}

private def knotGroupEquiv (A : Site S) {k : LongArc} (s : Cutoff k)
    (same : A.knot=k) (cut : HEq A.cutoff s) : A.groupLabel.carrier ≃* EvenReflectKnot.localGroup s := by
  subst k
  cases eq_of_heq cut
  exact MulEquiv.refl _

private theorem actualFacts (A : Site S) {k : LongArc} (s : Cutoff k) (T : FramedTube s)
    (same : A.knot=k) (cut : HEq A.cutoff s) (frame : HEq A.framed (preferred T))
    (infinite : orderOf (longitude T)=0) (group : EvenReflectKnot.LocalFacts s) : A.KnotFacts := by
  subst k
  cases eq_of_heq cut
  have eqn : A.framed=preferred T := eq_of_heq frame
  refine ⟨?_,group.torsionFree,group.centralizers,group.nonsolvable⟩
  change orderOf (BasedDiskGroup.toCenter A.cutoff (A.framed.constantLongitude 1))=0
  rw [eqn]
  exact ((BasedDiskGroup.toCenter A.cutoff).orderOf_eq _).trans infinite

private theorem distinguish {X : ClosedOriented 4} {S' : ClosedOriented 2}
    (Y : Embedded S X) (Z : Embedded S' X) (q : S.carrier) (p : S'.carrier)
    (hY : Y.NormalizedAt q) (hZ : Z.NormalizedAt p) (K : MarkedGroup.{0})
    (created : ¬Absent (Y.state q hY).toMarkedGroup K)
    (missing : Absent (Z.state p hZ).toMarkedGroup K)
    (opposite : Absent (Z.state p hZ).toMarkedGroup K.reversed) :
    ¬TopologicallyEquivalent Y.surfaceIn Z.surfaceIn := by
  rintro ⟨a,b,_,comm⟩
  obtain ⟨χ,pos,_⟩:=hY
  obtain ⟨η,positive,_⟩:=hZ
  obtain ⟨w,signed⟩:=MeridianBoundary.between Y.surfaceIn Z.surfaceIn Y.tube Z.tube
    a.val b comm q p χ η pos positive
  exact signed_obstruction created missing opposite ⟨_,signed⟩

/-- For a fixed starting embedding, run pairwise disjoint rows of local knots.
Every mark, cut-off, and framing refers to the actual corresponding site. -/
def RigidRows {S : ClosedOriented 2} {X : ClosedOriented 4} (g : ℕ) (B : Embedded S X)
    (k : ℕ→LongArc) (s : ∀n,Cutoff (k n)) (T : ∀n,FramedTube (s n)) : Prop :=
  ∃ (N : ℕ) (q : ℕ→S.carrier) (sites : ℕ→Fin N→Site S),2*g≤N ∧
    (∀ r i,let j:=Nat.pair r i.val
      (sites r i).knot=k j ∧ HEq (sites r i).cutoff (s j) ∧ HEq (sites r i).framed (preferred (T j))) ∧
    let Y := fun r=>B.perform (List.ofFn (sites r))
    (∀ r,HasGenus (Y r).surfaceIn.surface g ∧ (Y r).NormalizedAt (q r) ∧ Injective ((Y r).push (q r)) ∧
        topExtendable (Y r).surfaceIn=⊥ ∧ smoothExtendable (Y r).surfaceIn=⊥) ∧
    ∀ r v,r≠v → ¬TopologicallyEquivalent (Y r).surfaceIn (Y v).surfaceIn

/-- Any fixed physical seed with the uniform spectral histories gives the
same-family assertions by choosing mutually distinct local groups across all rows. -/
theorem rigid_rows_of_spectra {S : ClosedOriented 2} {X : ClosedOriented 4} {g : ℕ}
    (B : Embedded S X) (genus : HasGenus S g) {V : Type} [Group V]
    (histories : ∃ N : ℕ, 2*g≤N ∧
      ∀(k : ℕ→LongArc)(s : ∀n,Cutoff (k n))(T : ∀n,FramedTube (s n)),
      ∃(q : S.carrier)(A : Fin N→Site S)(norm : B.NormalizedAt q),
        (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (preferred (T i))) ∧
        TerminalTests B q A norm V)
    (k : ℕ→LongArc) (s : ∀n,Cutoff (k n)) (T : ∀n,FramedTube (s n))
    (longitudeInfinite : ∀ n,orderOf (longitude (T n))=0)
    (localGroups : ∀ n,EvenReflectKnot.LocalFacts (s n))
    (separate : ∀ i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (s i) ≃* EvenReflectKnot.localGroup (s j)))
    (excluded : ∀ i,¬∃ f : V →* EvenReflectKnot.localGroup (s i),Injective f) :
    RigidRows g B k s T := by
  classical
  obtain ⟨N,len,make⟩ := histories
  let key (r i : ℕ) := Nat.pair r i
  have row (r : ℕ) := make (fun i=>k (key r i)) (fun i=>s (key r i)) (fun i=>T (key r i))
  choose q A n marks tests using row
  let Y (r : ℕ) := B.perform (List.ofFn (A r))
  have norms (r : ℕ) : (Y r).NormalizedAt (q r) := B.normalized_history (q r) (List.ofFn (A r)) (n r)
  let E (r : ℕ) (i : Fin N) := knotGroupEquiv (A r i) (s (key r i.val)) (marks r i).1 (marks r i).2.1
  have facts (r : ℕ) (i : Fin N) : (A r i).KnotFacts :=
    actualFacts (A r i) _ _ (marks r i).1 (marks r i).2.1 (marks r i).2.2 (longitudeInfinite _) (localGroups _)
  have different (r v : ℕ) (i j : Fin N) (ne : (r,i.val)≠(v,j.val)) :
      ¬Nonempty ((A r i).groupLabel.carrier ≃* (A v j).groupLabel.carrier) := by
    rintro ⟨iso⟩
    exact separate _ _ (fun eqn=>ne (Nat.pairEquiv.injective eqn))
      ⟨(E r i).symm.trans (iso.trans (E v j))⟩
  have distinct (r : ℕ) : DistinctLabels (fun i=>(A r i).groupLabel) := by
    intro i j ne; rintro ⟨iso,_⟩
    exact different r r i j (fun eqn=>ne (Fin.ext (congrArg Prod.snd eqn))) ⟨iso⟩
  have absentSeed (r : ℕ) (i : Fin N) :
      ¬∃ f : V →* (A r i).groupLabel.carrier,Injective f := by
    rintro ⟨f,inj⟩
    exact excluded _ ⟨(E r i).toMonoidHom.comp f,(E r i).injective.comp inj⟩
  have result (r : ℕ) := (tests r).2 (facts r) (distinct r) (absentSeed r)
  refine ⟨N,q,A,len,marks,fun r=>⟨genus,norms r,(tests r).1,(result r).1,(result r).2.1⟩,?_⟩
  intro r v rv
  obtain ⟨i,present⟩ := (result r).2.2.1
  let label := (A r i).groupLabel
  have miss (j : Fin N) : ¬Nonempty ((A v j).groupLabel.carrier ≃* label.carrier) :=
    different v r j i (fun eqn=>rv (congrArg Prod.fst eqn).symm)
  have nonmeta := ProductRecognition.nonmetabelian_of_not_solvable (facts r i).nonsolvable
  have absent := (result v).2.2.2 label nonmeta (absentSeed r i) miss
  have reverse := (result v).2.2.2 label.reversed nonmeta (absentSeed r i) miss
  exact distinguish (Y r) (Y v) (q r) (q v) (norms r) (norms v) label present absent reverse

variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation

/-- A single smooth seed and common length produce countably many finite
actual surgery runs. The pairwise nonisomorphism and nonembedding tests
concern only the supplied knot groups. -/
theorem infinite_rigid_sphere {J : ClassicalKnot} (P : FramedPresentation J)
    (inc : OrientedCap.IncompressiblePeriphery J) (localFacts : EvenReflectKnot.LocalFacts P.cutoff)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀)
    (k : ℕ→LongArc) (s : ∀ n,Cutoff (k n)) (T : ∀ n,FramedTube (s n))
    (longitudeInfinite : ∀ n,orderOf (longitude (T n))=0)
    (localGroups : ∀ n,EvenReflectKnot.LocalFacts (s n))
    (separate : ∀ i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (s i) ≃* EvenReflectKnot.localGroup (s j)))
    (excluded : ∀ i,¬∃ f : EvenReflectKnot.localGroup P.cutoff →* EvenReflectKnot.localGroup (s i),Injective f) :
    ∃ B : Embedded Σ₀ S₄, RigidRows g B k s T := by
  obtain ⟨B,h⟩ := positioned_spectrum hg P inc localFacts trans smooth tw connected G gen
    centerless classify simple
  exact ⟨B,rigid_rows_of_spectra B (closedSurface_hasGenus g pos) h k s T longitudeInfinite localGroups separate excluded⟩
end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.infinite_rigid_sphere
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.rigid_rows_of_spectra
