import EmbeddedSurfaces.Geometry.RimOldFactor

/-! Change of the odd two-seam circuit across one actual replacement.
The second seam is traversed outwards and the first on the return. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "S" => F.surface.carrier
local notation "O" => oldInNew c s D h
local notation "N" => sectionMap c s D T h
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
variable {q r : F.surface.carrier} (θ : Circle)
  (a : Path q (entry c s θ)) (b : Path (exitPoint c s θ) r) (other : Path q r)
  (hq : q ∈ access c s) (hr : r ∈ access c s)
  (ha : ∀ t : unitInterval, a t ∈ access c s) (hb : ∀ t : unitInterval, b t ∈ access c s)
  (miss : ∀ u, other u ∈ access c s)

private def eqStep {M : Type*} [TopologicalSpace M] {x y : M} (e : x=y) : Arrow x y :=
  .mk ((Path.refl x).cast rfl e.symm)

private theorem move {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (f g : C(M,Y)) (e : f=g) {x y : M} (a : Path x y) :
    eqStep (DFunLike.congr_fun e x) ▷ (.mk a : Arrow _ _).map g =
    (.mk a : Arrow _ _).map f ▷ eqStep (DFunLike.congr_fun e y) := by
  subst g
  change (Path.Homotopic.Quotient.refl _ ▷ _)=(_ ▷ Path.Homotopic.Quotient.refl _)
  simp

include miss in
private theorem access_naturality :
    (.mk (switchPath c s D T h hq) : Arrow _ _) ▷ (.mk other : Arrow _ _).map N =
    (.mk other : Arrow _ _).map O ▷ .mk (switchPath c s D T h hr) := by
  let v : Path (⟨q,hq⟩ : access c s) ⟨r,hr⟩ := {
    toFun := fun t => ⟨other t,miss t⟩
    continuous_toFun := other.continuous.subtype_mk _
    source' := Subtype.ext other.source
    target' := Subtype.ext other.target }
  have e : (O).comp (into (access c s))=(N).comp (into (access c s)) :=
    ContinuousMap.ext fun x => (outside_section c s D T h x.property).symm
  exact move _ _ e v

include hr ha hb miss in
/-- Orient the circuit by the connector crossing this block, followed by
the reverse of the untouched connector. Crossing on the return gives
right multiplication by the inverse longitude. All paths use the same
exterior base and the canonical old-group homomorphism. -/
theorem bridging_cycle :
    let w := toLoop ((.mk (route c s θ a b) : Arrow q r) ▷ (.mk other : Arrow q r).symm)
    let ρ := mapBasedLoops N (.mk (switchPath c s D T h hq))
    let j : Loops (OpenComplement F.parametrization) (oldS q) →* Loops (OpenComplement (c.replaceMap k)) (O q) := oldFactor c s (oldOutside c s D h q)
    let l := inserted c s D T h θ a
    ρ w = l * j (onLoops oldS q w) ∧ ρ w⁻¹ = j (onLoops oldS q w⁻¹) * l⁻¹ := by
  let A : Arrow q r := .mk (route c s θ a b)
  let B : Arrow q r := .mk other
  let sw : Arrow _ _ := .mk (switchPath c s D T h hq)
  let w := toLoop (A ▷ B.symm)
  let ρ := mapBasedLoops N sw
  let j : Loops (OpenComplement F.parametrization) (oldS q) →* Loops (OpenComplement (c.replaceMap k)) (O q) := oldFactor c s (oldOutside c s D h q)
  let l := inserted c s D T h θ a
  have old : j (onLoops oldS q w) = onLoops O q w := by
    let C := oldOutside c s D h
    let oldι := Cutoff.outsideIntoOld c s
    rw [show onLoops oldS q w=onLoops oldι (C q) (onLoops C q w) from (onLoops_comp C oldι q w).symm]
    exact (oldFactor_on c s _ _).trans (onLoops_comp C (into _) q w)
  have f := vertical_path c s D T h θ a b hq hr ha hb
  have k := access_naturality c s D T h other hq hr miss
  have plus : ρ w=l*j (onLoops oldS q w) := by
    rw [old]
    apply toPathClass_injective
    change sw ▷ (A ▷ B.symm).map N ▷ sw.symm = toPathClass l ▷ (A ▷ B.symm).map O
    rw [map_trans,map_rev,map_trans,map_rev]
    calc
      _ = (sw ▷ A.map N) ▷ (sw ▷ B.map N).symm := by simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by rw [show sw ▷ A.map N = _ from f,show sw ▷ B.map N = _ from k]; simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]; rfl
  exact ⟨plus,by rw [map_inv,plus,mul_inv_rev,map_inv,map_inv]⟩
end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.bridging_cycle
