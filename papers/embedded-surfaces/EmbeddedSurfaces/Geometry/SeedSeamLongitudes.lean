import EmbeddedSurfaces.Geometry.SeedHorizontalBank
import EmbeddedSurfaces.Geometry.HorizontalNormal

/-! The oriented page boundaries on the preliminary surface, evaluated in
the same based knot inclusions as the horizontal restrictions. The first
odd boundary runs opposite to the increasing main angular parameter.
The small odd boundary uses the explicit second access. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.SeamLongitudes
open ProductMarking PolygonTransport HorizontalBank LongitudeSubgroups Rim RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable {g : ℕ} {G : Type*} [Group G]

/-- Evaluate the ordered product of commutators. Every second geometric
bank letter is taken inversely to realize the manuscript's handle basis. -/
def handles (v : Fin g → G) (n : ℕ) (hn : 2*n≤g) : G :=
  match n with
  | 0 => 1
  | j+1 => handles v j (by omega) * ⁅v ⟨2*j,by omega⟩, (v ⟨2*j+1,by omega⟩)⁻¹⁆

private theorem evaluates (f : GroupAt g →* G) (v : Fin g → G)
    (h : ∀ i, f (generator i)=v i) (n : ℕ) (hn : 2*n≤g) :
    f (PageCommutators.comms g n hn)=handles v n hn := by
  induction n with
  | zero => exact map_one f
  | succ n ih =>
    change f (_ * ⁅_,_⁻¹⁆)=handles v n _ * _
    rw [map_mul, map_commutatorElement, map_inv, h, h, ih]

def main (g : ℕ) (hg : 0<g) : Loops (Page g) (PageBoundary.south g) :=
  castGroup (rootSouth g) (toLoop (pathClass (MainBoundaryTurn.onceAround g hg)))

def exceptional (r : ℕ) : Loops (Page (2*r+1)) (PageBoundary.south _) :=
  castGroup (rootSouth _) (toLoop (.mk (OddBoundaryWord.basedLoop r)))

private theorem main_class (g : ℕ) (hg : 0<g) :
    main g hg = castGroup (rootSouth g) (toLoop (pathClass (PageCircuit.loop g hg))) := by
  exact congrArg (fun a : Arrow (PageCircuit.south g hg) (PageCircuit.south g hg) =>
    castGroup (rootSouth g) (toLoop (a.map (valMap g)))) (MainBoundaryTurn.sameClass g hg)

/-- Evaluation for any based homomorphism whose values on the common
polygon switches are known. -/
theorem even_eval (r : ℕ) (hr : 0<r) (f : Loops (Page (2*r)) (PageBoundary.south _) →* G)
    (v : Fin (2*r) → G) (h : ∀ i, f (castGroup (rootSouth _) (generator i))=v i) :
    f (main (2*r) (by omega)) = handles v r le_rfl := by
  rw [main_class,PageCommutators.even_word r hr]
  exact evaluates (f.comp (castGroup (rootSouth _)).toMonoidHom) v h r _

theorem odd_eval (r : ℕ) (f : Loops (Page (2*r+1)) (PageBoundary.south _) →* G)
    (v : Fin (2*r+1) → G) (h : ∀ i, f (castGroup (rootSouth _) (generator i))=v i) :
    f (main (2*r+1) (by omega))⁻¹ = (handles v r (by omega) * v (PageGaps.lastDisk r))⁻¹ ∧
    f (exceptional r)=v (PageGaps.lastDisk r) := by
  constructor
  · rw [map_inv,main_class,PageCommutators.odd_word,map_mul,map_mul,h]
    exact congrArg (fun x => (x * v (PageGaps.lastDisk r))⁻¹)
      (evaluates (f.comp (castGroup (rootSouth _)).toMonoidHom) v h r _)
  · rw [exceptional,OddBoundaryWord.based_word,h]

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

section General
variable (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (q : DiskAccess.outside p L (SectionTracks.widths a s))
local notation "ell" => longitude p L a s T χ
local notation "rho" => DiskPush.based p L a s (normalized a s T χ) q
local notation "U" => Horizontal.fromUpper p L a s q
local notation "V" => Horizontal.fromLower p L a s q

theorem both_letters (i : Fin g) :
    rho (U (castGroup (rootSouth _) (generator i)))=ell i ∧
    rho (V (castGroup (rootSouth _) (generator i)))=ell i := by
  let b:=Horizontal.pageBasis p L a s q
  let x:=b.symm (FreeGroup.of i)
  have e := Horizontal.both_words p L a s q (normalized a s T χ) x
  change rho (U x)=(FreeGroup.lift ell) (b x) ∧ rho (V x)=(FreeGroup.lift ell) (b x) at e
  rw [show b x=FreeGroup.of i from b.apply_symm_apply _,FreeGroup.lift_apply_of] at e
  simpa only [←HorizontalBank.letter p L a s q i] using e

/-- An assertion about the actual based normal push is witnessed by one
tube, one meridional character, and one basing arrow from the common roof.
The character is positive on every geometric disk meridian and vanishes
on the push of every surface loop. -/
def signedSection (P : (Loops (surface g) q.val →* Loops (DiskWhiskers.Exterior p L a)
    (DiskWhiskers.base p L a s)) → Prop) : Prop :=
  ∃ (D : ProductTube (DiskHistory.preliminary p L a))
    (c : Loops (DiskWhiskers.Exterior p L a) (DiskWhiskers.base p L a s) →* Zc),
    let f := D.unitSection (ContinuousMap.const _ 1)
    ∃ b : Arrow (DiskWhiskers.base p L a s) (f q.val),
      (∀ i, c (SurfaceFactor.signedMeridian p L a s i)=.ofAdd 1) ∧
      c.comp (mapBasedLoops f b)=1 ∧ P (mapBasedLoops f b)

private theorem realize (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0<g)
    (P : (Loops (surface g) q.val →* Loops (DiskWhiskers.Exterior p L a)
      (DiskWhiskers.base p L a s)) → Prop) (hP : P rho) : signedSection p L a s q P := by
  obtain ⟨c,hc,res⟩:=SurfaceFactor.extend_characters p L a s χ positive o v hg
  let D:=NormalGerm.productTube p L a s T
  obtain ⟨u,b,e⟩:=SurfaceFactor.based_normal p L a s (normalized a s T χ) q D
  refine ⟨D.reframe u,c,b,hc,?_,?_⟩
  · rw [e]; exact SurfaceFactor.calibrated p L a s T q χ positive c res
  · rw [e]; exact hP

end General

section Even
variable (r : ℕ) (hr : 0<r)
  (a : Fin (2*r) → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (q : DiskAccess.outside p L (SectionTracks.widths a s))

local notation "ell" => longitude p L a s T χ
local notation "rho" => DiskPush.based p L a s (normalized a s T χ) q
local notation "U" => Horizontal.fromUpper p L a s q
local notation "V" => Horizontal.fromLower p L a s q

theorem even_push :
    let w := main (2*r) (by omega)
    rho (U w)=handles ell r le_rfl ∧ rho (V w)=handles ell r le_rfl :=
  ⟨even_eval r hr ((rho).comp U) ell (fun i => (both_letters p L a s T χ q i).1),
   even_eval r hr ((rho).comp V) ell (fun i => (both_letters p L a s T χ q i).2)⟩
/-- Both copies of the even seam in the same normalized normal section. -/
theorem even_normal (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1)
    (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4)) :
    signedSection p L a s q (fun f =>
      let w := main (2*r) (by omega)
      f (U w)=handles ell r le_rfl ∧ f (V w)=handles ell r le_rfl) :=
  realize p L a s T χ q positive o v (by omega) _ (even_push p L r hr a s T χ q)

end Even

section Odd
variable (r : ℕ) (a : Fin (2*r+1) → LongArc) (s : ∀ i, Cutoff (a i))
  (T : ∀ i, FramedTube (s i)) (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (q : DiskAccess.outside p L (SectionTracks.widths a s))

local notation "ell" => longitude p L a s T χ
local notation "rho" => DiskPush.based p L a s (normalized a s T χ) q
local notation "U" => Horizontal.fromUpper p L a s q
local notation "V" => Horizontal.fromLower p L a s q

theorem odd_push :
    let b₁ := (main (2*r+1) (by omega))⁻¹
    let b₀ := exceptional r
    let v₁ := (handles ell r (by omega)*ell (PageGaps.lastDisk r))⁻¹
    let v₀ := ell (PageGaps.lastDisk r)
    (rho (U b₁)=v₁ ∧ rho (U b₀)=v₀) ∧ (rho (V b₁)=v₁ ∧ rho (V b₀)=v₀) :=
  ⟨odd_eval r ((rho).comp U) ell (fun i => (both_letters p L a s T χ q i).1),
   odd_eval r ((rho).comp V) ell (fun i => (both_letters p L a s T χ q i).2)⟩
/-- The same signed, globally normalized normal section reads both odd
seams on both horizontal pages. No longitude order hypothesis is used. -/
theorem odd_normal (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1)
    (o : Orientation 2 (surface (2*r+1))) (v : Orientation 4 (StandardSphere 4)) :
    signedSection p L a s q (fun f =>
      let b₁ := (main (2*r+1) (by omega))⁻¹
      let b₀ := exceptional r
      let v₁ := (handles ell r (by omega)*ell (PageGaps.lastDisk r))⁻¹
      let v₀ := ell (PageGaps.lastDisk r)
      (f (U b₁)=v₁ ∧ f (U b₀)=v₀) ∧ (f (V b₁)=v₁ ∧ f (V b₀)=v₀)) :=
  realize p L a s T χ q positive o v (by omega) _ (odd_push p L r a s T χ q)

end Odd

end EmbeddedSurfaces.Geometry.Seed.SeamLongitudes
#print axioms EmbeddedSurfaces.Geometry.Seed.SeamLongitudes.even_push
#print axioms EmbeddedSurfaces.Geometry.Seed.SeamLongitudes.odd_push

#print axioms EmbeddedSurfaces.Geometry.Seed.SeamLongitudes.even_normal
#print axioms EmbeddedSurfaces.Geometry.Seed.SeamLongitudes.odd_normal
