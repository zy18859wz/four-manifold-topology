module

public import Brunnian.Appendix.Complement
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Transport of local meridians

The transverse circle is taken in an open chart of the *pair*. There is no
assumption of smoothness on this chart or on the ambient homeomorphism that
carries it to a new chart. The base path is part of the witness throughout.
-/

@[expose] public section

noncomputable section

namespace Brunnian.Appendix

open Set

section PiOne

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The equivalence on fundamental groups uses the image of the basepoint. -/
def induced (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

def loopClass {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

theorem induced_loop (e : X ≃ₜ Y) {x : X} (p : Path x x) :
    induced e x (loopClass p) = loopClass (p.map e.continuous) := rfl

end PiOne

namespace Link

variable {n m : ℕ}

/-- An unoriented based meridian of a specified component. Either sense around
the component is allowed, by reflecting the transverse chart. -/
def IsMeridian (L : Link n m) (b : L.Complement) (i : Fin m)
    (μ : FundamentalGroup L.Complement b) : Prop :=
  ∃ a : E n × ℝ × ℝ → S (n + 2), Topology.IsOpenEmbedding a ∧
    (∀ u v, a (u, v) ∈ L.support ↔ v = 0) ∧ a (0, 0) ∈ L.component i ∧
    ∃ (x : L.Complement) (β : Path b x) (γ : Path x x),
      (∀ t, (γ t).val = a (0, Real.cos (2 * Real.pi * t.val), Real.sin (2 * Real.pi * t.val))) ∧
      μ = loopClass ((β.trans γ).trans β.symm)

/-- A surjection with prescribed values on some based meridians.
No freeness of the source is required. -/
def HasMeridionalEpi (L : Link n m) : Prop :=
  ∃ (b : L.Complement) (χ : FundamentalGroup L.Complement b →* FreeGroup (Fin m)),
    Function.Surjective χ ∧ ∀ i, ∃ μ, L.IsMeridian b i μ ∧ χ μ = FreeGroup.of i

variable {L U : Link n m} (h : S (n + 2) ≃ₜ S (n + 2)) (hh : h '' L.support = U.support)

theorem IsMeridian.transport {i j : Fin m} (hij : h '' L.component i = U.component j)
    {b : L.Complement} {μ : FundamentalGroup L.Complement b} (hμ : L.IsMeridian b i μ) :
    U.IsMeridian (complementHomeomorph h hh b) j (induced (complementHomeomorph h hh) b μ) := by
  obtain ⟨a, ha, flat, center, x, β, γ, turn, rfl⟩ := hμ
  let e := complementHomeomorph h hh
  refine ⟨h ∘ a, h.isOpenEmbedding.comp ha, ?_, ?_, e x, β.map e.continuous,
    γ.map e.continuous, ?_, ?_⟩
  · intro u v
    exact (mem_iff h hh (a (u, v))).symm.trans (flat u v)
  · rw [← hij]
    exact ⟨a (0, 0), center, rfl⟩
  · intro t
    exact congrArg h (turn t)
  · rw [induced_loop, Path.map_trans, Path.map_trans, Path.map_symm]

include hh in
/-- A homeomorphism of unlabelled pairs transports the Smythe–Gutiérrez
hypothesis. The induced map on the open complements and the relabelling
automorphism of the free group are both explicit. -/
theorem HasMeridionalEpi.transport (hn : 1 ≤ n) (hL : L.HasMeridionalEpi) :
    U.HasMeridionalEpi := by
  obtain ⟨σ, hσ⟩ := permutes_components h hh hn
  obtain ⟨b, χ, onto, mer⟩ := hL
  let e := complementHomeomorph h hh
  let φ := induced e b
  let ψ := (FreeGroup.map σ).comp (χ.comp φ.symm.toMonoidHom)
  refine ⟨e b, ψ, (FreeGroup.map_surjective σ.surjective).comp
    (onto.comp φ.symm.surjective), ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨μ, hμ, χμ⟩ := mer i
  refine ⟨φ μ, IsMeridian.transport h hh (hσ i) hμ, ?_⟩
  change FreeGroup.map σ (χ (φ.symm (φ μ))) = FreeGroup.of (σ i)
  rw [φ.symm_apply_apply, χμ, FreeGroup.map.of]

end Link
end Brunnian.Appendix

