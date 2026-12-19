module

public import Formal.Detector
public import Formal.Cancellation
public import Formal.Radial

@[expose] public section
noncomputable section
namespace Niu

namespace Frame
variable {G M X Z : Type} [Group G] [TopologicalSpace M] [T2Space M] [MetricSpace X]
    [ProperSpace X] [MetricSpace Z] {d : Deck G M X} {g : G}
    (a : Frame d g) (s : Charts g) (o : Orientation M) (I : Interpolation d.ρ)

def implantKer : ↥Rel →* ↥d.outer.ker :=
  a.patch.implant.codRestrict d.outer.ker (fun f =>
    (d.ker_iff _).mpr ⟨_, a.initial_over s f, a.initial_central s f⟩)

include s I in
theorem implant_null (f : ↥Rel) :
    (asMap 1).Homotopic (asMap (a.patch.implant f)) :=
  d.homotopy I (a.initial_over s f) (a.initial_central s f)

/-- Actual extension by the identity, on relative isotopy classes. -/
def J : B →* T o d.act := descendB ((d.classT o I).comp (a.implantKer s)) (by
  intro h hh
  apply Subtype.ext
  apply (topPaths o).eq_iff.mpr
  exact ⟨fun t => d.toPos o I (a.implantKer s (h t)), rfl,rfl,a.patch.implant_joint h hh⟩)

theorem J_apply (f : ↥Rel) : a.J s o I (qB f) = d.classT o I (a.implantKer s f) := rfl

theorem canonical_initial (hz : Subgroup.center G = ⊥) (f : ↥Rel) :
    d.canonical hz (a.implantKer s f) = a.mounted s f (preferredS f) :=
  d.central_unique hz (d.canonical_over hz _) (d.canonical_central hz _)
    (a.initial_over s f) (a.initial_central s f)

variable [ChartedSpace Euc4 M] {c : ℝ → X} {N : Strip → X} {v : Visual X Z}

theorem LJ (hz : Subgroup.center G = ⊥) (hi : ∀ x, Isometry (d.ρ x))
    (hk : CocompactDeck d.ρ) (h : NormalMap d g c N) (b : NormalBoundary v c N)
    (e : ∀ z, a.τ z = N z) :
    Function.LeftInverse (d.L o I hz hi hk (b.toRadial h)) (a.J s o I) := by
  intro l
  obtain ⟨f,rfl⟩ := qB_surjective l
  rw [J_apply, d.L_apply]
  obtain ⟨F,F₀,F₁,hc,hj,hinv,D,hD⟩ := a.cancel s f hi
  let P : unitInterval → ↥Rel :=
    fun t => (b.toRadial h).descend (F t) (hc t) ⟨D,hD t⟩
  have ep : qB (P 0) = qB (P 1) :=
    qB_eq_iff.mpr ⟨P,rfl,rfl,(b.toRadial h).descend_joint F hc D hD hj hinv⟩
  have e₀ : d.canonical hz (a.implantKer s f) = F 0 := (a.canonical_initial s hz f).trans F₀.symm
  have e₁ : ∀ z, F 1 (N z) = N (preferred f z) := by
    intro z
    rw [← e,← e,F₁]
  refine Eq.trans ?_ (ep.trans (b.descend_core h (F 1) (hc 1) ⟨D,hD 1⟩ f e₁))
  apply congrArg qB
  apply Subtype.ext
  apply Homeomorph.ext
  intro y
  change (b.toRadial h).down (d.canonical hz (a.implantKer s f)) y = (b.toRadial h).down (F 0) y
  rw [e₀]

end Frame

end Niu
