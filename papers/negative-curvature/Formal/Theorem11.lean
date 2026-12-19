module

public import Formal.Injections
public import Formal.ImplantPseudo
public import Formal.LocalPseudo

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold 𝓘(ℝ,Euc4) ∞ M] [T2Space M]

theorem Setup.pseudo_representative {q : M} (w : Setup q) (o : Orientation M)
    (δ : ℕ → RS) (six : E6raw δ) (collars : E3Side) (x : A) :
    let f := w.smoothImplant o (word δ x)
    qSm o f = (w.i o δ x).val ∧ (asMap 1).Homotopic (asMap f.val) ∧ Pseudo f.val := by
  obtain ⟨P,hP⟩ := pseudo_word (six.collared collars) x
  obtain ⟨a,b⟩ := w.representative o δ x
  exact ⟨a,b,w.smooth_patch.implant_pseudo hP⟩

variable [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
  (two : E2) (three : E3Tube) (four : E4) (collars : E3Side)
  (o : Orientation M) (q : M) (hn : HasNegativeCurvature M)

include two three four collars hn in
/-- Full theorem with the same local data for independence and pseudo-isotopy. -/
theorem theorem11_for (δ : ℕ → RS) (five : E5 δ) (six : E6raw δ) :
    ∃ (i : A →* S o (based q)) (J : B →* T o (based q)),
    (u o (based q)).comp i = J.comp (j δ) ∧ Function.Injective i ∧
    Function.Injective ((forgetMCG o).comp ((smAction o (based q)).ker.subtype.comp i)) ∧
    (∀ x : A, ∃ f : DiffPos o, qSm o f = (i x).val ∧
      (asMap 1).Homotopic (asMap f.val) ∧ Pseudo f.val) ∧
    (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
    (¬ FiniteDimensional ℚ (HOne (T o (based q)))) ∧
    (¬ Group.FG (S o (based q))) ∧ (¬ Group.FG (T o (based q))) := by
  let w := setup two three four o q hn
  rw [← w.action_eq]
  obtain ⟨h₁,h₂,_⟩ := w.injections o δ five
  exact ⟨w.i o δ,w.J o,w.diagram o δ,h₁,h₂,
    fun x => ⟨_,w.pseudo_representative o δ six collars x⟩,w.consequences o δ five⟩

include two three four collars hn in
/-- Niu's Theorem 1.1. The local existence hypothesis binds one witness,
and finite cyclic-cover triviality is absent. -/
theorem theorem11 (family : ∃ δ, E5 δ ∧ E6raw δ) :
    (∃ i : A →* S o (based q), Function.Injective i ∧
      Function.Injective ((forgetMCG o).comp ((smAction o (based q)).ker.subtype.comp i)) ∧
      ∀ x : A, ∃ f : DiffPos o, qSm o f = (i x).val ∧
        (asMap 1).Homotopic (asMap f.val) ∧ Pseudo f.val) ∧
    (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
    (¬ FiniteDimensional ℚ (HOne (T o (based q)))) ∧
    (¬ Group.FG (S o (based q))) ∧ (¬ Group.FG (T o (based q))) := by
  obtain ⟨δ,h,k⟩ := family
  obtain ⟨i,_,_,hinj,htop,hrep,hend⟩ :=
    theorem11_for two three four collars o q hn δ h k
  exact ⟨⟨i,hinj,htop,hrep⟩,hend⟩

end Niu
