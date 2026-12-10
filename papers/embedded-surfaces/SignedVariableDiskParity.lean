import PositiveEvenDiskMarking
import PositiveOddDiskMarking
import PositiveDiskStart
import DiskSeedStart
import MarkedParitySeed
import PhysicalForeignStages

/-! The physical parity construction and simultaneous exclusion for targets
with nonmetabelian quotient and no embedded copy of the vertical knot group. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6500
set_option maxHeartbeats 12000000
namespace EmbeddedSurfaces.Geometry.Seed.SignedVariableDiskParity
open FillTransport ProductMarking PageBoundary PageCover Labels Rim Rim.History Rim.Cutoff RimIncidence
open KnotAbelianization FramedSeedGroups NormalUpdate MarkedParitySeed RecognizedTower
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation

/-- The witness records the literal preliminary parametrization and the
one or two framed vertical replacements performed on that disk family. -/
def Realized {k : LongArc} (s : Cutoff k) {g : ℕ} (hg : 0<g) (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) : Prop :=
  ∃ (B : Embedded (closedSurface g hg) S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1)),
    (∃ (initial : Embedded (closedSurface g hg) S₄) (steps : List (FramedSite (closedSurface g hg)))
      (origin : initial.map=DiskHistory.preliminary pole chart arcs) (n : initial.NormalizedAt u),
      (∀ access : Path (DiskAssembly.terminalMeridian pole chart arcs (integralOrientation g hg) fourSphereOrientation ss hg).1
          (MixedHistoryAlexander.diskPoint hg arcs initial origin u), MixedHistoryAlexander.InitialSign hg arcs ss initial origin u n access) ∧ steps.length=1+g%2 ∧
      (∀ a∈steps,a.knot=k) ∧ B=initial.perform (steps.map FramedSite.site)) ∧
    Prepared (g:=g) hg B u b p ∧ ∀ F : MarkedGroup.{0},
      (∃ x y : commutator F.carrier, ¬Commute x y) →
      (¬∃ f : EvenReflectKnot.localGroup s →* F.carrier, Injective f) →
      DiskUnmarkedAbsence.All (Exterior B u) F

variable (k : LongArc) (s : Cutoff k) (T : FramedTube s) (inf : orderOf (longitude T)=0)
variable (facts : EvenReflectKnot.LocalFacts s)

include inf facts in
theorem even (r : ℕ) (hr : 0<r) (arcs : Fin (2*r) → LongArc)
    (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i,FramedTube (ss i)) (orders : ∀ i, orderOf (longitude (ts i))=0)
    (locals : ∀ i,EvenReflectKnot.LocalFacts (ss i)) : Realized s (by omega : 0<2*r) arcs ss := by
  let g := 2*r
  have hg : 0<g := by dsimp [g]; omega
  let o := integralOrientation g hg
  let v := fourSphereOrientation
  let pre := EvenVertical.preliminarySurface r pole chart arcs o v
  let q := Horizontal.upper g (south g)
  let Z := preferred T
  obtain ⟨D,fw,bw,M,a,hu,mark,edges,roofSign,initial,prior,inj,reg,inv⟩ :=
    PositiveEvenDiskMarking.realized r hr pole chart arcs ss ts k s T orders inf
  let roof := roofSign.choose
  let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fw bw s
  let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fw bw s
  let B : Embedded (closedSurface g hg) S₄ :=
    ⟨(c.replacement k).parametrization,(c.replacement k).embedded,nextTube c s D Z h,reg,inv⟩
  obtain ⟨norm,tf⟩ := MarkedEvenState.status r pole chart arcs o v c s D Z h 1 a hu hr mark
    initial edges (centerCharacter T) (center_positive T) ((centerEquiv T).isCyclic.mpr inferInstance) ss ts roof
  obtain ⟨C,emb,away,conn,p,signed⟩ := EvenFirstSmooth.first r hr 1 zero_lt_one
  let b := Band.ofRealization C
  have he := based_element o b p
  obtain ⟨e,pos,null,_,_⟩ := norm.signed_abelianization trivial
  let initialSurface : Embedded (closedSurface g hg) S₄ :=
    ⟨DiskHistory.preliminary pole chart arcs,DiskHistory.preliminary_embedding pole chart arcs,D,fw,bw⟩
  let site : FramedSite (closedSurface g hg) := ⟨M.chart,M.onto,k,s,T⟩
  let μχ := initial.choose
  have μpos := initial.choose_spec.1
  have startNorm := DiskSeedStart.normalized initialSurface q [site.site] (show B.NormalizedAt q from ⟨e,pos,null⟩)
    _ (DiskSeedStart.positive D c s h 1 a μχ μpos) (DiskSeedStart.cyclic hg pole chart arcs ss ts o v (initialSurface.section q))
  refine ⟨B,q,b,p,⟨initialSurface,[site],rfl,startNorm,PositiveDiskStart.initial hg arcs ss q D fw bw roofSign startNorm,by simp [g],by simp [site],rfl⟩,⟨away,conn,⟨e,pos,null⟩,inj,tf (fun i => (locals i).torsionFree) facts.torsionFree,?_,?_⟩,?_⟩
  · rw [he,signed,←show toLoop (.mk (EvenFirstCircuit.circuit (0:unitInterval) 1 (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr)))=
      EvenFirstWord.candidate r hr from EvenFirstCircuit.circuit_word ..]
    let i := FirstEvenLines.i₀ r hr
    let j := FirstEvenLines.i₁ r hr
    have different : i≠j := fun eqn => Nat.zero_ne_one (congrArg Fin.val eqn)
    have order := ((BasedDiskGroup.toCenter s).orderOf_eq _).trans inf
    have ax := EvenGeometricAxis.axis r pole chart arcs o v c s D Z h 1 a hu mark edges
      (centerCharacter T) (center_positive T) (longitude_null T) order (0:unitInterval) 1 i j
    have ker := EvenGeometricKernel.kernel r pole chart arcs o v c s D Z h 1 a hu hr mark edges initial
      (centerCharacter T) (center_positive T) (longitude_null T) order (0:unitInterval) 1 i j
    have root := EvenRootLift.lift_root r pole chart arcs o v c s D Z h 1 a hu mark
      (centerEquiv T) (center_positive T) (longitude_null T) (0:unitInterval) 1 i j (prior i j different)
    exact EvenFullPower.physical r pole chart arcs o v c s D Z h 1 a hu hr mark initial (centerCharacter T) (center_positive T)
      (0:unitInterval) 1 i j ss ts roof (fun i => (locals i).torsionFree) facts.torsionFree ax ker root
  · have reflect := EvenReflectKnot.reflect r pole chart arcs o v c s D h 1 a hu hr T mark edges initial ss ts roof inf facts
      (FirstEvenLines.i₀ r hr) (FirstEvenLines.i₁ r hr)
    exact (congrArg (CurveRecovery.reflectsCyclicConjugates (B.push q)) (he.trans signed)).mpr reflect
  · intro F nf sep
    obtain ⟨χ,hμ,_,hn,hs⟩ := initial
    have noOld := PhysicalForeignStages.preliminary pole chart arcs ss ts o v hg ((D.unitSection (.const _ 1)) q) nf (fun i => (locals i).centralizers)
    exact DiskUnmarkedAbsence.pull (normalMark c s D Z h 1 a (hu _))
      (PhysicalForeignStages.stage c s T edges.1 χ hμ (hs ▸ hn _)
        (DiskUnmarkedAbsence.pull (oldMark c s D h 1 a) noOld) facts nf sep)

private theorem independent {B : Type*} [Group B] (η : B →* Zc) (μ x : B)
    (pos : η μ=.ofAdd 1) (zero : η x=1) (inf : orderOf x=0) (a : ℤ) (ha : a≠0) : x^a∉Subgroup.zpowers μ := by
  rintro ⟨z,hz⟩
  change μ^z=x^a at hz
  have eqn := congrArg η hz
  rw [map_zpow,map_zpow,pos,zero,one_zpow] at eqn
  have zz : z=0 := by simpa using congrArg Multiplicative.toAdd eqn
  rw [zz,zpow_zero] at hz
  exact ha ((injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp inf)) (hz.symm.trans (zpow_zero x).symm))

private def datum {k : LongArc} (s : Cutoff k) (T : FramedTube s) (inf : orderOf (longitude T)=0)
    (facts : EvenReflectKnot.LocalFacts s) : SurgerySpan.KnotDatum (EvenGeometricReflection.leafMark s (centerCharacter T) (center_positive T)) where
  longitude := BasedDiskGroup.toCenter s (longitude T)
  commutes := (EvenMeridianMark.leaf_commutes s (preferred T)).symm
  independent := independent (centerCharacter T) _ _ (center_positive T) (longitude_null T)
    (((BasedDiskGroup.toCenter s).orderOf_eq _).trans inf)
  nullHomology := by
    rw [←Group.Abelianization.ker_of]
    apply (centerEquiv T).injective
    exact (longitude_null T).trans (centerEquiv T).map_one.symm
  ab := centerEquiv T
  positive := center_positive T
  torsionFree := facts.torsionFree
  centralizers := facts.centralizers
  nonsolvable := facts.nonsolvable

include inf facts in
theorem odd (r : ℕ) (hr : 0<r) (arcs : Fin (2*r+1) → LongArc)
    (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i,FramedTube (ss i)) (orders : ∀ i, orderOf (longitude (ts i))=0)
    (locals : ∀ i,EvenReflectKnot.LocalFacts (ss i)) : Realized s (by omega : 0<2*r+1) arcs ss := by
  let g := 2*r+1
  have hg : 0<g := by dsimp [g]; omega
  let o := integralOrientation g hg
  let v := fourSphereOrientation
  let pre := OddVertical.preliminarySurface r pole chart arcs o v
  let q := Horizontal.upper g (south g)
  let Z := preferred T
  obtain ⟨D,fw,bw,M,M₂,a,hu,a₂,hu₂,roofSign,mark,edges,edge,⟨χ,pos,hf,null,sl,cyc⟩,inj,reg,inv⟩ :=
    PositiveOddDiskMarking.with_initial r pole chart arcs ss ts k s T k s T hr orders inf inf
  let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fw bw s
  let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fw bw s
  let D₁ := nextTube c s D Z h
  have reg₁ := nextTube_smooth c s D Z h fw bw
  let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto D₁ reg₁.1 reg₁.2 s
  let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto D₁ reg₁.1 reg₁.2 s
  let B : Embedded (closedSurface g hg) S₄ :=
    ⟨(c₂.replacement k).parametrization,(c₂.replacement k).embedded,nextTube c₂ s D₁ Z h₂,reg,inv⟩
  obtain ⟨norm,tf⟩ := MarkedOddState.status r pole chart arcs o v c s D Z h 1 a hu c₂ s Z h₂ 1 a₂ hu₂
    mark edges χ pos null sl cyc (centerCharacter T) (center_positive T) (longitude_null T) ((centerEquiv T).isCyclic.mpr inferInstance)
    (centerCharacter T) (center_positive T) (longitude_null T) ((centerEquiv T).isCyclic.mpr inferInstance) ss ts
  obtain ⟨C,emb,away,conn,p,signed⟩ := OddFirstSmooth.first r 1 zero_lt_one
  let b := Band.ofRealization C
  have he := based_element o b p
  obtain ⟨e,pm,nu,_,_⟩ := norm.signed_abelianization trivial
  obtain ⟨refl,_,clean⟩ := OddPhysicalReflection.physical r pole chart arcs o v c s D Z h 1 a hu c₂ s Z h₂ 1 a₂ hu₂ hr mark edge
    χ pos hf null sl cyc (centerCharacter T) (center_positive T) (datum s T inf facts) rfl
    (centerCharacter T) (center_positive T) (datum s T inf facts) rfl
  have oldTF := OddDiskTorsion.torsion_free r pole chart arcs o v c s D h 1 a ss ts (fun i => (locals i).torsionFree)
  let initialSurface : Embedded (closedSurface g hg) S₄ :=
    ⟨DiskHistory.preliminary pole chart arcs,DiskHistory.preliminary_embedding pole chart arcs,D,fw,bw⟩
  let site : FramedSite (closedSurface g hg) := ⟨M.chart,M.onto,k,s,T⟩
  let site₂ : FramedSite (closedSurface g hg) := ⟨M₂.chart,M₂.onto,k,s,T⟩
  have startNorm := DiskSeedStart.normalized initialSurface q [site.site,site₂.site] (show B.NormalizedAt q from ⟨e,pm,nu⟩)
    _ (DiskSeedStart.positive D c s h 1 a χ pos) (DiskSeedStart.cyclic hg pole chart arcs ss ts o v (initialSurface.section q))
  refine ⟨B,q,b,p,⟨initialSurface,[site,site₂],rfl,startNorm,PositiveDiskStart.initial hg arcs ss q D fw bw roofSign startNorm,by simp [g],by simp [site,site₂],rfl⟩,⟨away,conn,⟨e,pm,nu⟩,inj,tf (fun i => (locals i).torsionFree) facts.torsionFree facts.torsionFree,?_,?_⟩,?_⟩
  · rw [he,signed]; exact clean oldTF
  · rw [he,signed]; exact refl
  · intro F nf sep
    have noOld := PhysicalForeignStages.preliminary pole chart arcs ss ts o v hg ((D.unitSection (.const _ 1)) q) nf (fun i => (locals i).centralizers)
    have noFirst := PhysicalForeignStages.stage c s T edges.1 χ pos (sl ▸ null _)
      (DiskUnmarkedAbsence.pull (oldMark c s D h 1 a) noOld) facts nf sep
    let V := secondVertex c s D Z h 1 a (hu _) c₂ s h₂ 1 a₂
    obtain ⟨η,det,_,_⟩ := edges.2.2.2.2
    let ψ := η.comp V.toMonoidHom
    have positive : ψ (oldMeridian c₂ s)=.ofAdd 1 := by
      rw [←edges.2.2.1]; exact det _
    let f := ((oldMark c s D h 1 a).symm.toMonoidHom.comp (onLoops (D.unitSection (.const _ 1)) q)).comp
      (onLoops (Horizontal.upper g) (south g))
    let correction := V.symm (Amalgam.left (oldEdge c s) (RimSurgery.knotEdge (meridian s.normalCircle 1)) (f (OddPeripheralMarks.correctionLoop r)))
    have null₂ : ψ (oldSlope c₂ s)=1 :=
      (SuccessorCharacter.on_conj ψ correction⁻¹ (oldSlope c₂ s)).symm.trans (det (1,.ofAdd 1))
    have edge₂ : Injective (oldEdge c₂ s) := fun _ _ eqn => edges.2.1 (congrArg (MulAut.conj correction⁻¹) eqn)
    exact DiskUnmarkedAbsence.pull (normalMark c₂ s D₁ Z h₂ 1 a₂ (hu₂ _))
      (PhysicalForeignStages.stage c₂ s T edge₂ ψ positive null₂ (DiskUnmarkedAbsence.pull V noFirst) facts nf sep)

variable {k}

def ForGenus (g : ℕ) (hg : 0<g) : Prop :=
  ∀ (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i)),
    (∀ i,orderOf (longitude (ts i))=0) → (∀ i,EvenReflectKnot.LocalFacts (ss i)) → Realized s hg arcs ss

private theorem along {g h : ℕ} {hg : 0<g} {hh : 0<h} (eqn : g=h) (proof : ForGenus s g hg) : ForGenus s h hh := by
  cases eqn; exact proof

theorem realized (g : ℕ) (hg : 3≤g) (T : FramedTube s) (inf : orderOf (longitude T)=0) (facts : EvenReflectKnot.LocalFacts s) :
    ForGenus s g (by omega) := by
  by_cases e : g%2=0
  · apply along s (g:=2*(g/2)) (by omega) (hg:=by omega)
    exact even k s T inf facts (g/2) (by omega)
  · apply along s (g:=2*(g/2)+1) (by omega) (hg:=by omega)
    exact odd k s T inf facts (g/2) (by omega)

end EmbeddedSurfaces.Geometry.Seed.SignedVariableDiskParity
#print axioms EmbeddedSurfaces.Geometry.Seed.SignedVariableDiskParity.even
#print axioms EmbeddedSurfaces.Geometry.Seed.SignedVariableDiskParity.odd
#print axioms EmbeddedSurfaces.Geometry.Seed.SignedVariableDiskParity.realized
