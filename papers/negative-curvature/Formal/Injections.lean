module

public import Formal.Strong
public import Formal.Geodesic
public import Formal.Barbells

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold 𝓘(ℝ,Euc4) ∞ M] [T2Space M]

namespace Setup
variable {q : M} (w : Setup q) (o : Orientation M)

def smoothImplant : RS →* DiffPos o :=
  (w.a.patch.implant.comp RelSm.subtype).codRestrict (positiveSmooth o) (fun f =>
    ⟨positive_of_homotopy o (w.a.implant_null w.s w.I f.val), w.smooth_patch.implant_sm f⟩)

def implantS : RS →* S o w.d.act :=
  ((qSm o).comp (w.smoothImplant o)).codRestrict (smAction o w.d.act).ker (fun f =>
    (w.a.implantKer w.s f.val).property)

def smoothJ : DSS →* S o w.d.act := descendD (w.implantS o) (by
  intro h hh
  apply Subtype.ext
  apply (smPaths o).eq_iff.mpr
  exact ⟨fun t => w.smoothImplant o (h t),rfl,rfl,w.smooth_patch.implant_sm_path h hh⟩)

@[simp] theorem smoothJ_qD (f : RS) :
    w.smoothJ o (qD f) = w.implantS o f := rfl

variable (δ : ℕ → RS)

/-- The map i on the direct sum, with the original increasing word order
used only for representatives. -/
def i : A →* S o w.d.act := (w.smoothJ o).comp (smoothLocal δ)

theorem i_apply (x : A) : w.i o δ x = w.implantS o (word δ x) := by
  rw [i,MonoidHom.comp_apply,smoothLocal_apply,smoothJ_qD]

theorem diagram : (u o w.d.act).comp (w.i o δ) = (w.J o).comp (j δ) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply,i_apply,MonoidHom.comp_apply,j_apply]
  rfl

theorem representative (x : A) :
    qSm o (w.smoothImplant o (word δ x)) = (w.i o δ x).val ∧
    (asMap 1).Homotopic (asMap (w.smoothImplant o (word δ x)).val) := by
  rw [w.i_apply]
  exact ⟨rfl,w.a.implant_null w.s w.I _⟩

theorem recovered :
    j δ = (w.L o).comp ((u o w.d.act).comp (w.i o δ)) := by
  rw [w.diagram]
  exact MonoidHom.ext fun x => (w.LJ o (j δ x)).symm

theorem injections (h : E5 δ) :
    Function.Injective (w.i o δ) ∧
    Function.Injective ((forgetMCG o).comp ((smAction o w.d.act).ker.subtype.comp (w.i o δ))) ∧
    Function.Injective (Group.Abelianization.of.comp (w.i o δ)) ∧
    Function.Injective (Group.Abelianization.of.comp ((u o w.d.act).comp (w.i o δ))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := detector (w.i o δ) (u o w.d.act) (w.L o) (j δ)
    (j_injective h) (w.recovered o δ)
  exact ⟨h₁,fun _ _ e => h₂ (Subtype.ext e),h₃,h₄⟩

theorem consequences (h : E5 δ) :
    (¬ FiniteDimensional ℚ (HOne (S o w.d.act))) ∧
    (¬ FiniteDimensional ℚ (HOne (T o w.d.act))) ∧
    (¬ Group.FG (S o w.d.act)) ∧ (¬ Group.FG (T o w.d.act)) :=
  conclusions (w.i o δ) (u o w.d.act) (w.L o) (j δ) (j_injective h) (w.recovered o δ)

end Setup

variable [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
  (two : E2) (three : E3Tube) (four : E4)
  (o : Orientation M) (q : M) (hn : HasNegativeCurvature M)

include two three four hn in
theorem ranks (five : ∃ δ, E5 δ) :
    (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
    (¬ FiniteDimensional ℚ (HOne (T o (based q)))) ∧
    (¬ Group.FG (S o (based q))) ∧ (¬ Group.FG (T o (based q))) := by
  obtain ⟨δ,h⟩ := five
  let w := setup two three four o q hn
  rw [← w.action_eq]
  exact w.consequences o δ h

end Niu
