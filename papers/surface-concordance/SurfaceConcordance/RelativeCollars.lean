import SurfaceConcordance.GenericFamilies
import SurfaceConcordance.RelativeApproximation
import Mathlib.Topology.Separation.Regular

/-! Scalar collar neighbourhoods allow successive relative approximation on a
cylinder with two time coordinates. All prescribed endpoint maps are retained. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
abbrev Box (S : Type*) := I × S × I
def zone (R T : Set I) : Set (Box S) := {z | z.1 ∈ R ∨ z.2.2 ∈ T}
theorem zone_open {R T : Set I} (u : IsOpen R) (v : IsOpen T) : IsOpen (zone (S:=S) R T) :=
  (u.preimage continuous_fst).union (v.preimage (continuous_snd.comp continuous_snd))
theorem zone_closed {R T : Set I} (u : IsClosed R) (v : IsClosed T) : IsClosed (zone (S:=S) R T) :=
  (u.preimage continuous_fst).union (v.preimage (continuous_snd.comp continuous_snd))
theorem zone_mono {R T R' T' : Set I} (u : R ⊆ R') (v : T ⊆ T') :
    zone (S:=S) R T ⊆ zone R' T' := fun _ h => h.imp (fun a => u a) (fun a => v a)
def ends : Set I := {0,1}
theorem shrink {R : Set I} (op : IsOpen R) (h : ends ⊆ R) :
    ∃ U, IsOpen U ∧ ends ⊆ U ∧ closure U ⊆ R :=
  normal_exists_closure_subset (((Set.finite_singleton _).insert _).isClosed) op h
theorem strict_of_not_end {t : I} (h : t ∉ ends) : 0 < t ∧ t < 1 := by
  exact ⟨lt_of_le_of_ne bot_le (fun e => h (Or.inl e.symm)),
    lt_of_le_of_ne le_top (fun e => h (Or.inr e))⟩
theorem box_int {z : Box S} (hr : z.1 ∉ ends) (ht : z.2.2 ∉ ends) :
    ((𝓡∂ 1).prod (cyl 2)).IsInteriorPoint z := by
  change z ∈ ((𝓡∂ 1).prod (cyl 2)).interior _
  rw [ModelWithCorners.interior_prod]
  exact ⟨Icc_isInteriorPoint_interior (strict_of_not_end hr),cylInterior _ (strict_of_not_end ht)⟩
def safe (K : Set (Box S)) : Set ((Box S) × (X × I)) :=
  {z | z.1 ∈ K ∨ z.2.2 ∈ Ioo 0 1}
theorem safe_open {K : Set (Box S)} (h : IsOpen K) : IsOpen (safe (X:=X) K) :=
  (h.preimage continuous_fst).union (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))

/-- The property to preserve before perturbing the middle of the family. -/
structure CollarData (T : I → Track f g) where
  r₀ : Set I
  r₁ : Set I
  t₀ : Set I
  t₁ : Set I
  or₀ : IsOpen r₀
  or₁ : IsOpen r₁
  ot₀ : IsOpen t₀
  ot₁ : IsOpen t₁
  mr₀ : (0:I) ∈ r₀
  mr₁ : (1:I) ∈ r₁
  mt₀ : (0:I) ∈ t₀
  mt₁ : (1:I) ∈ t₁
  er₀ : ∀ r ∈ r₀, T r = T 0
  er₁ : ∀ r ∈ r₁, T r = T 1
  et₀ : ∀ t ∈ t₀, ∀ r z, (T r).map (z,t) = (f z,t)
  et₁ : ∀ t ∈ t₁, ∀ r z, (T r).map (z,t) = (g z,t)

namespace CollarData
variable {T : I → Track f g} (d : CollarData T)
abbrev R := d.r₀ ∪ d.r₁
abbrev B := d.t₀ ∪ d.t₁
theorem inR : ends ⊆ d.R := by rintro x (rfl|h); exact Or.inl d.mr₀; exact Or.inr (h ▸ d.mr₁)
theorem inB : ends ⊆ d.B := by rintro x (rfl|h); exact Or.inl d.mt₀; exact Or.inr (h ▸ d.mt₁)

theorem smooth_on (gg₀ : Generic (T 0)) (gg₁ : Generic (T 1))
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g) :
    ContMDiffOn ((𝓡∂ 1).prod (cyl 2)) (cyl 4) ∞ (fun z : Box S => (T z.1).map z.2)
      (zone d.R d.B) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rcases hz with (hr|hr)|(ht|ht)
  · apply (gg₀.1.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.or₀.preimage continuous_fst).mem_nhds hr] with w hw using
      congrArg (fun A : Track f g => A.map w.2) (d.er₀ _ hw)
  · apply (gg₁.1.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.or₁.preimage continuous_fst).mem_nhds hr] with w hw using
      congrArg (fun A : Track f g => A.map w.2) (d.er₁ _ hw)
  · apply (((sf.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.ot₀.preimage (continuous_snd.comp continuous_snd)).mem_nhds ht]
      with w hw using d.et₀ _ hw _ _
  · apply (((sg.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.ot₁.preimage (continuous_snd.comp continuous_snd)).mem_nhds ht]
      with w hw using d.et₁ _ hw _ _

theorem fixed_regular (fi : Function.Injective f) (gi : Function.Injective g)
    (gg₀ : Generic (T 0)) (gg₁ : Generic (T 1)) (r : I) (u v : S × I)
    (hu : (r,u) ∈ zone d.R d.B) (hv : (r,v) ∈ zone d.R d.B)
    (n : u ≠ v) (e : (T r).map u = (T r).map v) :
    NormalSurjective pairModel (cyl 4) ((T r).map ∘ Prod.fst) ((T r).map ∘ Prod.snd) (u,v) := by
  by_cases hr : r ∈ d.R
  · have gen : Generic (T r) := hr.elim (fun h => d.er₀ _ h ▸ gg₀) (fun h => d.er₁ _ h ▸ gg₁)
    exact gen.2 ⟨_,n,e⟩
  have a := hu.resolve_left hr
  have b := hv.resolve_left hr
  have clock (w : S × I) (h : w.2 ∈ d.B) : ((T r).map w).2 = w.2 := by
    rcases h with h|h
    · exact congrArg Prod.snd (d.et₀ _ h r w.1)
    · exact congrArg Prod.snd (d.et₁ _ h r w.1)
  have ht := (clock u a).symm.trans ((congrArg Prod.snd e).trans (clock v b))
  exfalso
  apply n
  apply Prod.ext _ ht
  rcases a with a|a
  · exact fi (congrArg Prod.fst ((d.et₀ _ a r u.1).symm.trans (e.trans (d.et₀ _ (ht ▸ a) r v.1))))
  · exact gi (congrArg Prod.fst ((d.et₁ _ a r u.1).symm.trans (e.trans (d.et₁ _ (ht ▸ a) r v.1))))
end CollarData
end SurfaceConcordance.Geometric
