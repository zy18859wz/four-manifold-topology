import MarkedEvenFirstRigidity
import MarkedOddFirstRigidity
import ParityFillingSites
import EmbeddedSurfaces.Surface.LabelRigidBands

/-! The first knot, all disk knots, and both odd vertical knots may be the
same framed long knot. Both parities retain the actual smooth first annulus,
its basepath, normalized section, torsion-free exterior and rigidity data. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.Seed.MarkedParitySeed
open FillTransport ProductMarking PageBoundary PageCover Labels Rim Rim.History Rim.Cutoff RimIncidence
open KnotAbelianization FramedSeedGroups NormalUpdate
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base

local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation
def based {g : ℕ} (o : Orientation 2 (surface g)) {q : surface g}
    (b : Band g) (p : Path q (b.core 1)) : BasedCurve (orientedSurface g o) q :=
  ⟨b.param o,.mk p⟩

theorem based_element {g : ℕ} (o : Orientation 2 (surface g)) {q : surface g}
    (b : Band g) (p : Path q (b.core 1)) :
    (based o b p).element = toLoop (.mk p ▷ .mk (Cutoff.turn.map b.core.continuous) ▷
      (Path.Homotopic.Quotient.mk p).symm) := by
  unfold BasedCurve.element ParamCurve.turn
  rw [←Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  rfl

def Prepared {g : ℕ} (hg : 0<g) (B : Embedded (closedSurface g hg) S₄) (u : surface g)
    (b : Band g) (p : Path u (b.core 1)) : Prop :=
  let w := (based (integralOrientation g hg) b p).element
  u ∉ b.chart.source ∧ IsPathConnected (range b.core)ᶜ ∧
  B.NormalizedAt u ∧ Injective (B.push u) ∧ IsMulTorsionFree (Exterior B u) ∧
  PowerTransport.Clean (Boundary.meridian B.tube.boundary u) (B.push u w) ∧
  CurveRecovery.reflectsCyclicConjugates (B.push u) w

def ExistsPrepared (g : ℕ) (hg : 0<g) : Prop :=
  ∃ (B : Embedded (closedSurface g hg) S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1)), Prepared (g:=g) hg B u b p

variable (k : LongArc) (s : Cutoff k) (T : FramedTube s) (inf : orderOf (longitude T)=0)
variable (facts : EvenReflectKnot.LocalFacts s)

include inf facts in
theorem even (r : ℕ) (hr : 0<r) : ExistsPrepared (2*r) (by omega) := by
  let g := 2*r
  have hg : 0<g := by dsimp [g]; omega
  let pre := EvenVertical.preliminarySurface r pole chart (fun _ => k) (integralOrientation g hg) fourSphereOrientation
  obtain ⟨D,fw,bw,M,a,hu,mark,edge,norm,tf,inj,reg,inv,C,emb,away,conn,p,signed,axis,ker,root,clean,refl⟩ :=
    MarkedEvenFirstRigidity.realized r hr pole chart (fun _ => k) (fun _ => s) (fun _ => T) k s T 1 zero_lt_one (fun _ => inf) inf
  let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fw bw s
  let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fw bw s
  let B : Embedded (closedSurface g hg) S₄ :=
    ⟨(c.replacement k).parametrization,(c.replacement k).embedded,nextTube c s D (preferred T) h,reg,inv⟩
  let b := Band.ofRealization C
  have he := based_element (integralOrientation g hg) b p
  obtain ⟨e,pos,null,_,_⟩ := norm.signed_abelianization trivial
  refine ⟨B,_,b,p,away,conn,⟨e,pos,null⟩,inj,tf (fun _ => facts.torsionFree) facts.torsionFree,?_,?_⟩
  · rw [he]; exact clean (fun _ => facts.torsionFree) facts.torsionFree
  · rw [he]; exact refl facts

include inf facts in
theorem odd (r : ℕ) (hr : 0<r) : ExistsPrepared (2*r+1) (by omega) := by
  let g := 2*r+1
  have hg : 0<g := by dsimp [g]; omega
  let pre := OddVertical.preliminarySurface r pole chart (fun _ => k) (integralOrientation g hg) fourSphereOrientation
  obtain ⟨D,fw,bw,M,M₂,a,hu,a₂,hu₂,mark,edge,norm,tf,inj,reg,inv,C,emb,away,conn,p,signed,axis,rig⟩ :=
    MarkedOddFirstRigidity.realized r pole chart (fun _ => k) (fun _ => s) (fun _ => T) k s T k s T hr 1 zero_lt_one (fun _ => inf) inf inf
  let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fw bw s
  let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fw bw s
  let tube := nextTube c s D (preferred T) h
  have reg₁ := nextTube_smooth c s D (preferred T) h fw bw
  let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto tube reg₁.1 reg₁.2 s
  let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto tube reg₁.1 reg₁.2 s
  let B : Embedded (closedSurface g hg) S₄ :=
    ⟨(c₂.replacement k).parametrization,(c₂.replacement k).embedded,nextTube c₂ s tube (preferred T) h₂,reg,inv⟩
  let b := Band.ofRealization C
  have he := based_element (integralOrientation g hg) b p
  obtain ⟨e,pos,null,_,_⟩ := norm.signed_abelianization trivial
  obtain ⟨refl,_,clean⟩ := rig facts facts
  refine ⟨B,_,b,p,away,conn,⟨e,pos,null⟩,inj,tf (fun _ => facts.torsionFree) facts.torsionFree facts.torsionFree,?_,?_⟩
  · rw [he]; exact clean (fun _ => facts.torsionFree)
  · rw [he]; exact refl

private theorem along {a b : ℕ} {ha : 0<a} {hb : 0<b} (e : a=b) (h : ExistsPrepared a ha) : ExistsPrepared b hb := by
  cases e
  exact h

include inf facts in
theorem all_genera (g : ℕ) (hg : 3≤g) : ExistsPrepared g (by omega) := by
  by_cases h : g%2=0
  · have a : 2*(g/2)=g := by omega
    exact along a (even k s T inf facts (g/2) (by omega))
  · have a : 2*(g/2)+1=g := by omega
    exact along a (odd k s T inf facts (g/2) (by omega))

end EmbeddedSurfaces.Geometry.Seed.MarkedParitySeed
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedParitySeed.even
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedParitySeed.odd
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedParitySeed.all_genera
