import SurfaceConcordance.GenericConcatDerivative
import SurfaceConcordance.GenericConcatSmooth
import SurfaceConcordance.Reparametrize

/-! Genericity under concatenation and simultaneous reversal of both clocks.
No regularity of a concatenated coincidence locus is presumed. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology Concat
open scoped Manifold ContDiff

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    {f g h : C(S,X)} {A : Track f g} {B : Track g h}

theorem time_surj (y : X × I)
    {k l : I → I} (hk : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ k)
    (hl : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ l (k y.2))
    (e : l (k y.2) = y.2) (r : k ∘ l =ᶠ[𝓝 (k y.2)] id) :
    Function.Surjective (fun v : Euc 4 × Euc 1 =>
      (show Euc 4 × Euc 1 from mfderiv (cyl 4) (cyl 4) (timeMap k) y v)) := by
  have hx : ContMDiff (cyl 4) (cyl 4) ∞ (timeMap (P:=X) k) := smooth_time hk
  have inv : ContMDiffAt (cyl 4) (cyl 4) ∞ (timeMap l) (timeMap k (y)) :=
    smooth_time_at hl
  have right : timeMap k ∘ timeMap l =ᶠ[𝓝 (timeMap k (y))] id := by
    filter_upwards [(continuous_snd.continuousAt (x:=timeMap k (y))).eventually r]
      with w hw using Prod.ext rfl hw
  exact tangent_surj_of_local_section (J':=cyl 4) (x:=y) (k:=timeMap k) (l:=timeMap l) hx inv (Prod.ext rfl e) right

theorem transport_time {a b : C(S × I,X × I)} (u : OrderedDouble a)
    (reg : NormalSurjective pairModel (cyl 4) (a ∘ Prod.fst) (a ∘ Prod.snd) u.val)
    (ha : ContMDiff (cyl 2) (cyl 4) ∞ a) (hb : ContMDiff (cyl 2) (cyl 4) ∞ b)
    {k l : I → I} (hk : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ k)
    (hl : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ l (k (a u.val.1).2))
    (e : l (k (a u.val.1).2) = (a u.val.1).2)
    (r : k ∘ l =ᶠ[𝓝 (k (a u.val.1).2)] id)
    (comm : ∀ z, b (timeMap k z) = timeMap k (a z)) :
    NormalSurjective pairModel (cyl 4) (b ∘ Prod.fst) (b ∘ Prod.snd)
      (timeMap k u.val.1,timeMap k u.val.2) := by
  have hs : ContMDiff (cyl 2) (cyl 2) ∞ (timeMap (P:=S) k) := smooth_time hk
  let j : (S × I) × (S × I) → (S × I) × (S × I) :=
    fun z => (timeMap k z.1,timeMap k z.2)
  have hj : ContMDiff pairModel pairModel ∞ j :=
    (hs.comp contMDiff_fst).prodMk (hs.comp contMDiff_snd)
  have ca : (b ∘ Prod.fst) ∘ j = timeMap k ∘ (a ∘ Prod.fst) := funext fun z => comm z.1
  have cb : (b ∘ Prod.snd) ∘ j = timeMap k ∘ (a ∘ Prod.snd) := funext fun z => comm z.2
  exact transport_normal (J:=pairModel) (J':=cyl 4) (j:=j) (k:=timeMap k)
    (a':=b ∘ Prod.fst) (b':=b ∘ Prod.snd) reg u.property.2 (ha.comp contMDiff_fst)
    (ha.comp contMDiff_snd) (hb.comp contMDiff_fst) (hb.comp contMDiff_snd)
    hj (smooth_time hk) (time_surj (a u.val.1) hk hl e r) ca cb

/-- Genericity of the glued map, assuming only injectivity at the shared end. -/
theorem Generic.concat (ha : Generic A) (hb : Generic B) (gi : Function.Injective g) :
    Generic (Concat.concat A B) := by
  have H := smooth_concat ha hb
  refine ⟨H,?_⟩
  intro z
  rcases lt_or_gt_of_ne (no_seam A B gi z) with lt|gt
  · obtain ⟨u,rfl⟩ := (in_low A B gi z).mpr lt
    change (concatMap A B (timeMap low u.val.1)).2 < mid at lt
    rw [map_low] at lt
    exact transport_time (b:=(Concat.concat A B).map) u (ha.2 u) ha.1 H
      smooth_low (smooth_unlow lt) (unlow_low _)
      (by filter_upwards [gt_mem_nhds lt] with t ht using low_unlow (le_of_lt ht)) (map_low A B)
  · obtain ⟨u,rfl⟩ := (in_high A B gi z).mpr gt
    change mid < (concatMap A B (timeMap high u.val.1)).2 at gt
    rw [map_high] at gt
    exact transport_time (b:=(Concat.concat A B).map) u (hb.2 u) hb.1 H
      smooth_high (smooth_unhigh gt) (unhigh_high _)
      (by filter_upwards [lt_mem_nhds gt] with t ht using high_unhigh (le_of_lt ht)) (map_high A B)

/-- Reversing source and target clocks preserves genericity. -/
theorem Generic.reversed (ha : Generic A) : Generic A.reversed := by
  have hs : ContMDiff (cyl 2) (cyl 2) ∞ (Track.flipTime S) := smooth_time smooth_flip
  have hx : ContMDiff (cyl 4) (cyl 4) ∞ (Track.flipTime X) := smooth_time smooth_flip
  have H : ContMDiff (cyl 2) (cyl 4) ∞ A.reversed.map := hx.comp (ha.1.comp hs)
  refine ⟨H,?_⟩
  intro z
  let u : OrderedDouble A.map := ⟨(Track.flipTime S z.val.1, Track.flipTime S z.val.2),
    (Track.flipTime S).injective.ne z.property.1, (Track.flipTime X).injective z.property.2⟩
  have h := transport_time (b:=A.reversed.map) u (ha.2 u) ha.1 H
    smooth_flip smooth_flip.contMDiffAt (unitInterval.symm_symm _)
    (Eventually.of_forall unitInterval.symm_symm) A.reversed_flipTime
  have e : (timeMap unitInterval.symm u.val.1,timeMap unitInterval.symm u.val.2) = z.val :=
    Prod.ext (Track.flipTime_twice _) (Track.flipTime_twice _)
  rw [e] at h
  exact h

end SurfaceConcordance.Geometric
