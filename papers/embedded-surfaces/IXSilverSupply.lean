import IXSilverMeridian

/-! The two applications of Silver–Whitten in §15 of version 2: one to the
prescribed knot and one to a knot with zero Alexander module. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian SeifertGeometry Rim

local notation "o₁" => round 0
local notation "o₃" => round 2

private theorem zero_above (realize : Realization) (K : ClassicalKnot)
    (P : MeridianCover K.val o₁ o₃) (zero : Subsingleton P.AlexanderModule)
    (bound : ℝ) : ∃ L : Covered o₁ o₃,
    Hyperbolic L.knot ∧ bound < knotVolume L.knot ∧ Subsingleton L.cover.AlexanderModule := by
  obtain ⟨J,L,rfl,hL,hv,⟨e⟩⟩ := above realize K bound
  let : Subsingleton (Invariant (meridian J.cover)) := subsingleton_at P zero _
  let : Subsingleton J.cover.AlexanderModule := (comparison J.cover).injective.subsingleton
  exact ⟨L,hL,hv,e.injective.subsingleton⟩

/-- The actual knot-group and positive cyclic-cover sequence. Its first
volume exceeds any requested bound and all subsequent ones grow strictly. -/
theorem sequence (realize : Realization) (empty : ∃ U : Covered o₁ o₃, Subsingleton U.cover.AlexanderModule)
    (bound : ℝ) : ∃ A : ℕ → Covered o₁ o₃,
      (∀ i, Hyperbolic (A i).knot ∧ Subsingleton (A i).cover.AlexanderModule) ∧
      bound < knotVolume (A 0).knot ∧ StrictMono (fun i => knotVolume (A i).knot) := by
  classical
  obtain ⟨U,hU⟩ := empty
  choose next hyp large zero using zero_above realize U.knot U.cover hU
  let A : ℕ → Covered o₁ o₃ := Nat.rec (next bound) (fun _ prev => next (knotVolume prev.knot))
  refine ⟨A,?_, large bound, strictMono_nat_of_lt_succ (fun i => large (knotVolume (A i).knot))⟩
  intro i
  cases i <;> exact ⟨hyp _,zero _⟩

/-- One common physical supply for the prescribed knot in both main theorems.
The selected input cover uses the actual meridian chosen with its Silver–Whitten
witness. Distinct later groups and the exclusion of injection from the vertical
group are proved using their concrete volumes. -/
theorem select (rigid : DiscreteRigidity) (realize : Realization)
    (empty : ∃ U : Covered o₁ o₃, Subsingleton U.cover.AlexanderModule)
    (straight : ∀ J : Covered o₁ o₃, Hyperbolic J.knot →
      ∃ m : OrientedLongModel J, OrientedCap.IncompressiblePeriphery m.representative)
    (facts : ∀ J : Covered o₁ o₃, Hyperbolic J.knot → HyperbolicGroupFacts J.group)
    (K : ClassicalKnot) :
    ∃ J : Covered o₁ o₃, J.knot = K ∧ DiscreteSupply.Selection J := by
  classical
  obtain ⟨J,sharp,eqK,hs,_,eqv⟩ := above realize K 0
  obtain ⟨L,hl,_,mono⟩ := sequence realize empty (knotVolume sharp.knot)
  let input (A : Covered o₁ o₃) (h : Hyperbolic A.knot) : FramedInput o₁ o₃ :=
    let m := (straight A h).choose
    ⟨A,m,m.frame.infinite (straight A h).choose_spec (KnotAbelianization.preferred m.frame.tube),
      m.localFacts (facts A h)⟩
  let source := input (L 0) (hl 0).1
  let target (n : ℕ) := input (L (n+1)) (hl (n+1)).1
  refine ⟨J,eqK,input sharp hs,source,target,eqv,(hl 0).2,fun i => (hl (i+1)).2,?_,?_⟩
  · rintro i j ne ⟨e⟩
    let E := (target i).model.group.symm.trans (e.trans (target j).model.group)
    exact ne (Nat.succ.inj (mono.injective
      (rigid.ordinary_volume _ _ (hl (i+1)).1 (hl (j+1)).1 ⟨E⟩)))
  · rintro i ⟨f,inj⟩
    let e := source.model.group.symm
    let d := (target i).model.group
    exact rigid.excludes _ _ (hl 0).1 (hl (i+1)).1 (mono (Nat.zero_lt_succ i))
      ⟨d.toMonoidHom.comp (f.comp e.toMonoidHom),d.injective.comp (inj.comp e.injective)⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.sequence
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.select
