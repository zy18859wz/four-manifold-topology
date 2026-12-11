import SurfaceConcordance.SevenIndexActual
import SurfaceConcordance.SevenIndexCoverBand
import SurfaceConcordance.Theorem61
import Mathlib.Analysis.Complex.OperatorNorm

/-! A regular sublevel on an oriented product, and the free two-element
action used below. The ambient quotient theorem is applied before
restricting to the closed sublevel. -/
noncomputable section
namespace SurfaceConcordance
open Geometric SmoothInterior Set Topology Manifold
open scoped Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Classical. Lee, Introduction to Smooth Manifolds, second edition,
Theorems 21.13 and 15.36, and Proposition 5.47(a). The sublevel is
presented by an embedding and the restriction of the orbit projection.
The projection on its open interior is recorded using a total function
which is constrained only on the strict sublevel. -/
axiom External.regular_quotient_domain
    {m : ℕ} {M V A Y : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace A] [TopologicalSpace Y] (dim : m + Module.finrank ℝ V = 4)
    (o : OrientedAtlas m M) (τ : M × V → M × V)
    (smooth : ContMDiff ((𝓡 m).prod 𝓘(ℝ,V)) ((𝓡 m).prod 𝓘(ℝ,V)) ∞ τ)
    (inv : Function.Involutive τ) (free : ∀ x,τ x ≠ x)
    (preserve : ∀ x, ∀ e ∈ o.charts, ∀ d ∈ o.charts, x.1 ∈ e.source → (τ x).1 ∈ d.source →
      0 < LinearMap.det (fderiv ℝ
        (Prod.map d (id : V → V) ∘ τ ∘ Prod.map e.symm (id : V → V)) (e x.1,x.2)).toLinearMap)
    (g : M × V → ℝ) (sg : ContMDiff ((𝓡 m).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ g)
    (invariant : ∀ x, g (τ x) = g x)
    (reg : ∀ x, g x = 0 → ∃ c : ℝ → M × V, c 0 = x ∧
      ContMDiffAt 𝓘(ℝ,ℝ) ((𝓡 m).prod 𝓘(ℝ,V)) ∞ c 0 ∧ HasDerivAt (g ∘ c) 2 0)
    (nonempty : ∃ x, g x < 0) (j : A → M × V) (embed : IsEmbedding j)
    (image : range j = {x | g x ≤ 0})
    (q : A → Y) (quot : IsQuotientMap q)
    (fibers : ∀ a b, q a = q b ↔ j b = j a ∨ j b = τ (j a)) :
    T2Space Y ∧ SecondCountableTopology Y ∧
    ∃ chart : ChartedSpace (EuclideanHalfSpace 4) Y, letI := chart
    ∃ manifold : IsManifold (𝓡∂ 4) ∞ Y, letI := manifold
      Nonempty (InteriorOrientation (𝓡∂ 4) Y) ∧
      (∀ a, q a ∈ (𝓡∂ 4).interior Y ↔ g (j a) < 0) ∧
      letI := euclidean (𝓡∂ 4) Y
      ∃ l : M × V → space (𝓡∂ 4) Y,
        (∀ a, g (j a) < 0 → (l (j a)).val = q a) ∧
        ∀ x, g x < 0 → IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ,V)) (𝓡 4) ∞ l x

namespace DiskBundle
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

def flipLinear : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap

theorem flip_sign : LinearMap.det flipLinear.toLinearMap = -1 := by
  change LinearMap.det (-Complex.conjAe.toLinearEquiv.toLinearMap) = -1
  rw [← neg_one_smul ℝ Complex.conjAe.toLinearEquiv.toLinearMap,LinearMap.det_smul,
    Complex.det_conjAe,Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  norm_num

def energy (x : E × ℂ) : ℝ := ‖x.2‖ ^ 2 - 1

theorem energy_regular [ChartedSpace (Euc 2) E] (x : E × ℂ) (h : energy x = 0) :
    ∃ c : ℝ → E × ℂ, c 0 = x ∧
      ContMDiffAt 𝓘(ℝ,ℝ) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ c 0 ∧ HasDerivAt (energy ∘ c) 2 0 := by
  let c : ℝ → E × ℂ := fun t => (x.1,((1:ℝ)+t) • x.2)
  have cw : ContDiff ℝ ∞ (fun t : ℝ => ((1:ℝ)+t) • x.2) := by fun_prop
  refine ⟨c,by simp [c],contMDiffAt_const.prodMk cw.contMDiff.contMDiffAt,?_⟩
  have eq : energy ∘ c = fun t : ℝ => (1+t)^2 - 1 := by
    ext t
    simp only [Function.comp_apply,energy,c,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      show ‖x.2‖ ^ 2 = 1 from sub_eq_zero.mp h,mul_one]
  rw [eq]
  simpa using ((((hasDerivAt_id' (0:ℝ)).const_add (1:ℝ)).pow 2).sub_const (1:ℝ))

def placeDisk (p : E × Disk) : E × ℂ := (p.1,p.2.val)

theorem disk_embed : IsEmbedding (placeDisk (E:=E)) :=
  IsEmbedding.id.prodMap IsEmbedding.subtypeVal

omit [TopologicalSpace E] in
theorem disk_image : range (placeDisk (E:=E)) = {x | energy x ≤ 0} := by
  ext x
  change _ ↔ ‖x.2‖ ^ 2 - 1 ≤ 0
  constructor
  · rintro ⟨⟨e,z⟩,rfl⟩
    have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
    change ‖z.val‖ ^ 2 - 1 ≤ 0
    nlinarith [norm_nonneg z.val]
  · intro h
    exact ⟨(x.1,⟨x.2,by rw [Metric.mem_closedBall,dist_zero_right]; nlinarith⟩),rfl⟩

namespace Double
variable (D : Double π)
def ambientTurn : E × ℂ → E × ℂ := Prod.map D.deck flipLinear

theorem turn_involution : Function.Involutive D.ambientTurn := by
  intro x
  refine Prod.ext (D.involution _) ?_
  change -conj (-conj x.2) = x.2
  simp

theorem energy_invariant (x : E × ℂ) : energy (D.ambientTurn x) = energy x := by
  change ‖-conj x.2‖ ^ 2 - 1 = ‖x.2‖ ^ 2 - 1
  simp

theorem fibers_placed (x y : E × Disk) :
    D.q x = D.q y ↔ placeDisk y = placeDisk x ∨ placeDisk y = D.ambientTurn (placeDisk x) := by
  rw [D.eq]
  exact or_congr (disk_embed.injective.eq_iff.symm) (disk_embed.injective.eq_iff (a:=y) (b:=D.turn x)).symm

variable [ChartedSpace (Euc 2) E]

/-- The change of local orientation in the covering surface. -/
def Reverses (o : OrientedAtlas 2 E) : Prop :=
  ∀ x, ∀ e ∈ o.charts, ∀ d ∈ o.charts, x ∈ e.source → D.deck x ∈ d.source →
    ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (d ∘ D.deck ∘ e.symm) L (e x) ∧
      LinearMap.det L.toLinearMap < 0

theorem positive_turn (o : OrientedAtlas 2 E) (rev : D.Reverses o) (x : E × ℂ)
    (e : OpenPartialHomeomorph E (Euc 2)) (he : e ∈ o.charts)
    (d : OpenPartialHomeomorph E (Euc 2)) (hd : d ∈ o.charts)
    (ex : x.1 ∈ e.source) (dx : (D.ambientTurn x).1 ∈ d.source) :
    0 < LinearMap.det (fderiv ℝ
      (Prod.map d (id : ℂ → ℂ) ∘ D.ambientTurn ∘ Prod.map e.symm (id : ℂ → ℂ))
        (e x.1,x.2)).toLinearMap := by
  obtain ⟨L,hL,neg⟩ := rev _ e he d hd ex dx
  have a : HasFDerivAt (Prod.map (d ∘ D.deck ∘ e.symm) flipLinear)
      (L.prodMap flipLinear) (e x.1,x.2) :=
    HasFDerivAt.prodMap (p:=(e x.1,x.2)) hL (flipLinear.hasFDerivAt)
  change 0 < LinearMap.det (fderiv ℝ (Prod.map (d ∘ D.deck ∘ e.symm) flipLinear)
    (e x.1,x.2)).toLinearMap
  rw [a.fderiv]
  change 0 < LinearMap.det (LinearMap.prodMap L.toLinearMap flipLinear.toLinearMap)
  rw [LinearMap.det_prodMap,flip_sign]
  linarith

variable [T2Space E] [SecondCountableTopology E] [ConnectedSpace E] [IsManifold (𝓡 2) ∞ E]

theorem disk_domain (o : OrientedAtlas 2 E) (rev : D.Reverses o)
    (deck_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ D.deck) :
    SecondCountableTopology D.Total ∧
    ∃ chart : ChartedSpace (EuclideanHalfSpace 4) D.Total, letI := chart
    ∃ man : IsManifold (𝓡∂ 4) ∞ D.Total, letI := man
      Nonempty (InteriorOrientation (𝓡∂ 4) D.Total) ∧
      ((𝓡∂ 4).boundary D.Total).Nonempty ∧
      (∀ a : E × Disk, D.q a ∈ (𝓡∂ 4).interior D.Total ↔ ‖a.2.val‖ < 1) ∧
      letI := euclidean (𝓡∂ 4) D.Total
      ∃ l : E × ℂ → space (𝓡∂ 4) D.Total,
        (∀ a : E × Disk, ‖a.2.val‖ < 1 → (l (placeDisk a)).val = D.q a) ∧
        ∀ x, ‖x.2‖ < 1 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ l x := by
  have smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.ambientTurn :=
    (deck_smooth.comp contMDiff_fst).prodMk (flipLinear.contDiff.contMDiff.comp contMDiff_snd)
  have sg : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℝ) ∞ (energy (E:=E)) :=
    (show ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2 - 1) from
      (contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.comp contMDiff_snd
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  have lt (z : E × ℂ) : energy z < 0 ↔ ‖z.2‖ < 1 := by
    unfold energy
    constructor <;> intro t <;> nlinarith [norm_nonneg z.2]
  obtain ⟨_,sc,ch,man,o',inter,l,on,loc⟩ := External.regular_quotient_domain
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]) o D.ambientTurn smooth D.turn_involution
    (fun a e => D.free _ (congrArg Prod.fst e)) (D.positive_turn o rev)
    energy sg D.energy_invariant energy_regular ⟨(x,0),by simp [energy]⟩
    placeDisk disk_embed disk_image D.q D.quotient.isQuotientMap D.fibers_placed
  letI := ch
  letI := man
  have hi (a : E × Disk) : D.q a ∈ (𝓡∂ 4).interior D.Total ↔ ‖a.2.val‖ < 1 :=
    (inter a).trans (lt _)
  refine ⟨sc,ch,man,o',?_,hi,l,fun a h => on a ((lt _).mpr h),fun z h => loc z ((lt _).mpr h)⟩
  refine ⟨D.q (x,pos 1),?_⟩
  rw [← ModelWithCorners.compl_interior,mem_compl_iff,hi]
  simp [pos]

end Double
end DiskBundle
end SurfaceConcordance
