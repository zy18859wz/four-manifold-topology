import SignedFamilyAssembly

/-! Algebraic conditions on actual framed sphere surfaces that are preserved by a marked exterior-group equivalence. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels RimIncidence RecognizedTower SurgerySpan
/-- A genuine surface homeomorphism whose based action is compatible with
any positive-meridian-preserving exterior automorphism is isotopic to one.
The connector on the parameter surface is arbitrary. -/
def Embedded.PortableRigid {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (q : S.carrier) : Prop :=
  ∀ (h : positive S) (δ : Arrow q (h.val q)) (Φ : Exterior B q ≃* Exterior B q),
    Φ (Boundary.meridian B.tube.boundary q)=Boundary.meridian B.tube.boundary q →
    (∀ t,Φ (B.push q t)=B.push q (Based.equivalence h.val δ t)) →
    h∈isotopicToOne (positive S)

/-- Two actual complement groups cannot be isomorphic by a map taking the
distinguished meridian to the other meridian or its inverse. -/
def Embedded.SignedSeparated {S T : ClosedOriented 2} {X Y : ClosedOriented 4}
    (B : Embedded S X) (q : S.carrier) (C : Embedded T Y) (p : T.carrier) : Prop :=
  ¬∃ e : Exterior B q ≃* Exterior C p,
    e (Boundary.meridian B.tube.boundary q)=Boundary.meridian C.tube.boundary p ∨
    e (Boundary.meridian B.tube.boundary q)=(Boundary.meridian C.tube.boundary p)⁻¹

variable {o : Orientation 4 (StandardSphere 4)} {S : ClosedOriented 2} {I : Type}
  {labels : I→MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
  (B : Embedded S (roundSphere 4 (by decide) o)) (n : B.NormalizedAt q)
  (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q)) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)

include faith tf clean reflects in
private theorem core (L : List (MarkedSite labels knots q))
    (first : ∀ M∈L.head?,d.cls=M.site.coreCurve.cls) (adj : L.IsChain MarkedSite.Linked)
    (unique : (L.map MarkedSite.label).Nodup) (sep : DistinctLabels labels)
    (absent : ∀ i,Absent (B.state q n).toMarkedGroup (labels i)) (simple : SimpleIsotopy S) :
    let Y:=B.perform (L.map MarkedSite.site)
    let H:=stabilizer S (L.map fun M=>M.site.coreCurve.cls)
    H=⊥ → Y.PortableRigid q := by
  intro Y H trivial h δ Φ mer push
  have recovery:=B.intrinsic_recovery labels knots q n faith tf L d.element clean reflects
    (MarkedSite.head_class labels knots q L first) adj unique sep absent
  have fixed : (QuotientGroup.mk h : MappingClass S) ∈ H := by
    intro cl hm
    obtain ⟨M,hM,rfl⟩:=List.mem_map.mp hm
    obtain ⟨v,ev,eqn⟩:=M.based_core
    have cl : v.cls=M.site.coreCurve.cls := congrArg ParamCurve.cls ev
    have hit:=recovery (Based.equivalence h.val δ) Φ mer push M hM
    rw [←eqn] at hit
    rw [←cl]
    exact fixed_of_recovered simple v (cl ▸ M.core_nonseparating) h δ hit
  rw [trivial,Subgroup.mem_bot] at fixed
  exact (QuotientGroup.eq_one_iff h).mp fixed

variable (sites : I→Site S) (facts : ∀ i,(sites i).KnotFacts) (away : ∀ i,q∉AnnularCut.removed (sites i).cylinder (sites i).cutoff.d)
  (cuts : ∀ i,CompactPage (sites i)) (order : List I)
  (first : ∀ i∈order.head?,d.cls=(sites i).coreCurve.cls)
  (adj : order.IsChain (fun i j=>(cuts i).successor (sites j))) (nd : order.Nodup)
  (sep : DistinctLabels (fun i=>(sites i).groupLabel))
  (absent : ∀ i,Absent (B.state q n).toMarkedGroup (sites i).groupLabel)
  (simple : SimpleIsotopy S)

include facts away cuts faith tf clean reflects first adj nd sep absent simple in
theorem Embedded.polygon_portable :
    let Y:=B.perform (order.map sites)
    let H:=stabilizer S (order.map fun i=>(sites i).coreCurve.cls)
    H=⊥ → Y.PortableRigid q := by
  let P (i:I):=(cuts i).model.physicalPage sites facts q i (away i) (cuts i).arc (cuts i).positiveGenus
  let M (i:I):=(P i).marked
  have f : ∀ v∈(order.map M).head?,d.cls=v.site.coreCurve.cls := by
    intro v hv
    cases hi : order.head? with
    | none => simp [List.head?_map,hi] at hv
    | some i =>
      obtain rfl : M i=v := by simpa [List.head?_map,hi] using hv
      exact first i (by simp [hi])
  have links : (order.map M).IsChain MarkedSite.Linked:=List.isChain_map_of_isChain M (fun i j h=>(P i).linked (P j) h) adj
  have lab : (order.map M).map MarkedSite.label=order := by simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have sit : (order.map M).map MarkedSite.site=order.map sites := by simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have cl : (order.map M).map (fun v=>v.site.coreCurve.cls)=order.map (fun i=>(sites i).coreCurve.cls) := by
    simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have h:=core B n faith tf d clean reflects (order.map M) f links (lab.symm ▸ nd) sep absent simple
  dsimp only at h ⊢
  rwa [sit,cl] at h

end EmbeddedSurfaces.Geometry.Rim.History

namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History RimIncidence Labels RecognizedTower RoofStep
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation

def PortableTests {S : ClosedOriented 2} {X : ClosedOriented 4} {N : ℕ}
    (B : Embedded S X) (q : S.carrier) (A : Fin N→Site S) (norm : B.NormalizedAt q) (V : Type) [Group V] : Prop :=
  let Y:=B.perform (List.ofFn A)
  let n:=B.normalized_history q (List.ofFn A) norm
  let G:=(Y.state q n).toMarkedGroup
  Injective (Y.push q) ∧ ((∀i,(A i).KnotFacts) → DistinctLabels (fun i=>(A i).groupLabel) →
    (∀i,¬∃ f : V→*(A i).groupLabel.carrier,Injective f) →
    Y.PortableRigid q ∧
    (∃i,¬Absent G (A i).groupLabel) ∧
    ∀ K : MarkedGroup.{0},(∃ x y : commutator K.carrier, ¬Commute x y) →
      (¬∃ f : V→*K.carrier,Injective f) → (∀i,¬Nonempty ((A i).groupLabel.carrier ≃* K.carrier)) → Absent G K)

def PortableSpectra (B : Embedded Σ₀ S₄) (V : Type) [Group V] : Prop :=
    ∃ N : ℕ,2*g≤N ∧
      ∀ (k : ℕ→LongArc) (s : ∀i,Cutoff (k i)) (T : ∀i,FramedTube (s i)),
        ∃(q : surface g)(A : Fin N→Site Σ₀)(norm : B.NormalizedAt q),
          (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i))) ∧
          PortableTests B q A norm V

theorem portable_spectra {V : Type} [Group V] (B : Embedded Σ₀ S₄) (u : surface g) (b : Band g)
    (p : Path u (b.core 1)) (ready : MarkedParitySeed.Prepared pos B u b p)
    (excluded : ∀ K : MarkedGroup.{0},(∃x y : commutator K.carrier,¬Commute x y) →
      (¬∃ f : V→*K.carrier,Injective f) → DiskUnmarkedAbsence.All (Exterior B u) K)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀) :
    PortableSpectra hg B V := by
  obtain ⟨F,t,_,_,_,rig,make⟩:=position_history hg B u b p ready trans smooth tw connected G gen centerless classify
  let D:=List.ofFn F.band++t
  have len : 2*g≤D.length := by simp [D]
  refine ⟨D.length,len,?_⟩
  intro k s T
  obtain ⟨q,A,cuts,n,marks,links,stages,_⟩:=make k s T
  let d:=MarkedParitySeed.based ori b p
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let move : Path q u:=PathConnectedSpace.somePath q u
  obtain ⟨_,_,n₀,faith,tf,clean,ref⟩:=ready
  obtain ⟨_,faith',tf',clean',ref'⟩:=B.move_first move d n₀ faith tf clean ref
  have same:=site_labels ori D A (fun i=>(marks i).2.2.2.1)
  have first : ∀i∈(List.finRange D.length).head?,(atStart move d).cls=(A i).coreCurve.cls := by
    intro i hi
    have v:=congrArg List.head? same
    rw [List.head?_map,show (List.finRange D.length).head?=some i from hi] at v
    exact (Option.some.inj (v.trans (first_label ori F t))).symm
  have old (K : MarkedGroup.{0}) (nm : ∃ x y : commutator K.carrier, ¬Commute x y)
      (h : ¬∃ f : V→*K.carrier,Injective f) : Absent (B.state q n).toMarkedGroup K :=
    DiskUnmarkedAbsence.pull (rebase (move.symm.map B.section.continuous)) (excluded K nm h) _
  refine ⟨q,A,n,fun i=>⟨(marks i).1,(marks i).2.1,(marks i).2.2.1⟩,?_,?_⟩
  · have h := (stages (List.ofFn A).length).1
    change Injective ((B.perform ((List.ofFn A).take (List.ofFn A).length)).push q) at h
    rwa [List.take_length] at h
  · intro facts sep foreign
    have oldAt (i) := old (A i).groupLabel (ProductRecognition.nonmetabelian_of_not_solvable (facts i).nonsolvable) (foreign i)
    have cert:=B.polygon_portable n faith' tf' (atStart move d) clean' ref' A facts (fun i=>(marks i).2.2.2.2.1)
      cuts (List.finRange D.length) first links (List.nodup_finRange _) sep oldAt simple (same.symm ▸ rig)
    refine ⟨?_,?_,?_⟩
    · change (B.perform (List.ofFn A)).PortableRigid q
      rw [List.ofFn_eq_map]; exact cert
    · have present := (B.polygon_history A facts q (fun i=>(marks i).2.2.2.2.1) cuts n faith' tf'
        (List.finRange D.length) (atStart move d) clean' ref' first links (List.nodup_finRange _) sep).1
      have hn : List.finRange D.length ≠ [] := by
        intro h
        have z:=congrArg List.length h
        simp only [List.length_finRange,List.length_nil] at z
        omega
      refine ⟨(List.finRange D.length).getLast hn,?_⟩
      let judge (L : List (Site Σ₀)) := ¬Absent ((B.perform L).state q (B.normalized_history q L n)).toMarkedGroup
        (A ((List.finRange D.length).getLast hn)).groupLabel
      change judge (List.ofFn A)
      rw [List.ofFn_eq_map]
      exact present _ (by simp [List.getLast?_eq_getLast_of_ne_nil hn])
    · intro K nm absentK diff
      let judge (L : List (Site Σ₀)) := Absent ((B.perform L).state q (B.normalized_history q L n)).toMarkedGroup K
      change judge (List.ofFn A)
      rw [List.ofFn_eq_map]
      exact B.polygon_excludes n faith' tf' (atStart move d) clean' ref' A facts (fun i=>(marks i).2.2.2.2.1)
        cuts (List.finRange D.length) first links (List.nodup_finRange _) K nm (old K nm absentK) (fun i _=>diff i)


end EmbeddedSurfaces.Geometry.Seed.FillTransport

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

/-- For a fixed starting embedding, run pairwise disjoint rows of local knots.
Every mark, cut-off, and framing refers to the actual corresponding site. -/
def PortableRows {S : ClosedOriented 2} {X : ClosedOriented 4} (g : ℕ) (B : Embedded S X)
    (k : ℕ→LongArc) (s : ∀n,Cutoff (k n)) (T : ∀n,FramedTube (s n)) : Prop :=
  ∃ (N : ℕ) (q : ℕ→S.carrier) (sites : ℕ→Fin N→Site S),2*g≤N ∧
    (∀ r i,let j:=Nat.pair r i.val
      (sites r i).knot=k j ∧ HEq (sites r i).cutoff (s j) ∧ HEq (sites r i).framed (preferred (T j))) ∧
    let Y := fun r=>B.perform (List.ofFn (sites r))
    (∀ r,HasGenus (Y r).surfaceIn.surface g ∧ (Y r).NormalizedAt (q r) ∧ Injective ((Y r).push (q r)) ∧
        (Y r).PortableRigid (q r)) ∧
    ∀ r v,r≠v → (Y r).SignedSeparated (q r) (Y v) (q v)

/-- Any fixed physical seed with the uniform spectral histories gives the
same-family assertions by choosing mutually distinct local groups across all rows. -/
theorem portable_rows_of_spectra {S : ClosedOriented 2} {X : ClosedOriented 4} {g : ℕ}
    (B : Embedded S X) (genus : HasGenus S g) {V : Type} [Group V]
    (histories : ∃ N : ℕ, 2*g≤N ∧
      ∀(k : ℕ→LongArc)(s : ∀n,Cutoff (k n))(T : ∀n,FramedTube (s n)),
      ∃(q : S.carrier)(A : Fin N→Site S)(norm : B.NormalizedAt q),
        (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (preferred (T i))) ∧
        PortableTests B q A norm V)
    (k : ℕ→LongArc) (s : ∀n,Cutoff (k n)) (T : ∀n,FramedTube (s n))
    (longitudeInfinite : ∀ n,orderOf (longitude (T n))=0)
    (localGroups : ∀ n,EvenReflectKnot.LocalFacts (s n))
    (separate : ∀ i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (s i) ≃* EvenReflectKnot.localGroup (s j)))
    (excluded : ∀ i,¬∃ f : V →* EvenReflectKnot.localGroup (s i),Injective f) :
    PortableRows g B k s T := by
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
  refine ⟨N,q,A,len,marks,fun r=>⟨genus,norms r,(tests r).1,(result r).1⟩,?_⟩
  intro r v rv
  obtain ⟨i,present⟩ := (result r).2.1
  let label := (A r i).groupLabel
  have miss (j : Fin N) : ¬Nonempty ((A v j).groupLabel.carrier ≃* label.carrier) :=
    different v r j i (fun eqn=>rv (congrArg Prod.fst eqn).symm)
  have nonmeta := ProductRecognition.nonmetabelian_of_not_solvable (facts r i).nonsolvable
  have absent := (result v).2.2 label nonmeta (absentSeed r i) miss
  have reverse := (result v).2.2 label.reversed nonmeta (absentSeed r i) miss
  exact signed_obstruction present absent reverse

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.polygon_portable
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.portable_spectra
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.portable_rows_of_spectra
