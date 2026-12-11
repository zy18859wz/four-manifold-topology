import SurfaceConcordance.EightUniformHomotopy
import SurfaceConcordance.EightUniformAtlas

/-! The isomorphism of pullbacks for two collapse choices is smooth and
preserves the first coordinate over the entire retained locus. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
variable {E : Type} [TopologicalSpace E] {p : C(E,Z)} {c d : C(W,Z)}

theorem follow (cov : IsCoveringMap p) (F : c.Homotopy d) :
    ∃ (j : C(Pull p c,Pull p d)) (L : C(I × Pull p c,E)),
      (∀ t x,p (L (t,x)) = F (t,x.val.2)) ∧ (∀ x,L (0,x) = x.val.1) ∧
      (∀ x,L (1,x) = (j x).val.1) ∧ (∀ x,(j x).val.2 = x.val.2) := by
  let A : C(I × Pull p c,Z) :=
    ⟨fun z => F (z.1,z.2.val.2),F.continuous.comp
      (continuous_fst.prodMk ((forget p c).continuous.comp continuous_snd))⟩
  let f : C(Pull p c,E) := ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩
  have a (x) : A (0,x) = p (f x) := (F.apply_zero _).trans x.property.symm
  let L := cov.liftHomotopy A f a
  have proj (t x) : p (L (t,x)) = F (t,x.val.2) := congrFun (cov.liftHomotopy_lifts A f a) (t,x)
  let j : C(Pull p c,Pull p d) :=
    ⟨fun x => ⟨(L (1,x),x.val.2),(proj 1 x).trans (F.apply_one _)⟩,
      ((L.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
        (forget p c).continuous).subtype_mk _⟩
  exact ⟨j,L,proj,cov.liftHomotopy_zero A f a,fun _ => rfl,fun _ => rfl⟩

theorem over_smooth {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (Euc 4) A] [ChartedSpace (Euc 4) B]
    {q : C(A,W)} {r : C(B,W)}
    (dq : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ q) (dr : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ r)
    (j : C(A,B)) (over : ∀ x,r (j x) = q x) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ j := by
  have proj : ContMDiff (𝓡 4) (𝓡 4) ∞ ((r : B → W) ∘ j) :=
    (show (r : B → W) ∘ j = q from funext over).symm ▸ dq.contMDiff
  intro x
  let h := dr (j x)
  apply (h.contMDiffAt_localInverse.comp x (f:=(r : B → W) ∘ j) (proj x)).congr_of_eventuallyEq
  filter_upwards [j.continuous.continuousAt.eventually h.localInverse_eventuallyEq_left]
    with y hy using hy.symm

theorem canonical (H : History Z k P B φ W) (cov : IsCoveringMap p)
    (hc : H.Retracts c) (hd : H.Retracts d)
    [ChartedSpace (Euc 4) (Pull p c)] [ChartedSpace (Euc 4) (Pull p d)]
    (dc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c))
    (dd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p d)) :
    ∃ j : Diffeomorph (𝓡 4) (𝓡 4) (Pull p c) (Pull p d) ∞,
      (∀ x,forget p d (j x) = forget p c x) ∧
      (∀ x z, H.Keeps z x.val.2 → (j x).val = x.val) := by
  obtain ⟨F,fix⟩ := H.retracts_homotopic hc hd
  obtain ⟨j,L,proj,start,finish,over⟩ := follow cov F
  obtain ⟨k,M,proj',start',finish',over'⟩ := follow cov F.symm
  have eq (x : Pull p c) (y : Pull p d) (e : x.val.2 = y.val.2) :
      (j x).val.1 = y.val.1 ↔ x.val.1 = (k y).val.1 := by
    let a (t : I) := L (t,x)
    let b (t : I) := M (unitInterval.symm t,y)
    have ca : Continuous a := L.continuous.comp (continuous_id.prodMk continuous_const)
    have cb : Continuous b := M.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
    have ab : (p : E → Z) ∘ a = (p : E → Z) ∘ b := by
      funext t
      change p (L (t,x)) = p (M (unitInterval.symm t,y))
      rw [proj,proj',ContinuousMap.Homotopy.symm_apply,e]
      simp
    have zero : a 0 = x.val.1 := start x
    have one : a 1 = (j x).val.1 := finish x
    have zero' : b 0 = (k y).val.1 := by simp only [b,unitInterval.symm_zero,finish']
    have one' : b 1 = y.val.1 := by simp only [b,unitInterval.symm_one,start']
    rw [← one,← one',← zero,← zero']
    exact ⟨fun h => congrFun (cov.eq_of_comp_eq ca cb ab 1 h) 0,
      fun h => congrFun (cov.eq_of_comp_eq ca cb ab 0 h) 1⟩
  have left (x) : k (j x) = x := Subtype.ext (Prod.ext
    (((eq x (j x) (over x).symm).mp rfl).symm) ((over' _).trans (over _)))
  have right (y) : j (k y) = y := Subtype.ext (Prod.ext
    ((eq (k y) y (over' y)).mpr rfl) ((over _).trans (over' _)))
  refine ⟨⟨⟨j,k,left,right⟩,over_smooth dc dd j over,over_smooth dd dc k over'⟩,over,?_⟩
  intro x z hz
  have pc (t : I) : p (L (t,x)) = z := (proj t x).trans (fix t z _ hz)
  have st := cov.const_of_comp (L.continuous.comp (continuous_id.prodMk (continuous_const (y:=x))))
    (fun a b => (pc a).trans (pc b).symm) 1 0
  exact Prod.ext ((finish x).symm.trans (st.trans (start x))) (over x)

end SurfaceConcordance.Sum.Glue.Six.History
