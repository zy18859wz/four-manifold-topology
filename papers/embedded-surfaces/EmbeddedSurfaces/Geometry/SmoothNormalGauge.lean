import EmbeddedSurfaces.Geometry.SeedNormalSection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth representative of a circle-valued normal gauge and the actual
basepoint track comparing the induced preliminary push-offs. -/
noncomputable section

open Set Function Topology ContinuousMap Manifold
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen

namespace EmbeddedSurfaces.Geometry.SmoothNormalGauge

private def angular {X : Type*} [TopologicalSpace X] (f : C(X,ℂ)) (h : ∀ x, f x ≠ 0) : C(X,Circle) :=
  ⟨fun x => ⟨‖f x‖⁻¹ • f x, mem_sphere_zero_iff_norm.mpr (by simp [norm_ne_zero_iff.mpr (h x)])⟩,
    ((f.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul f.continuous).subtype_mk _⟩

/-- Approximate a continuous circle-valued map by a smooth complex-valued map
in the ball of radius one half. The normalized straight segments give a
homotopy through circle-valued maps to a smooth gauge. -/
theorem representative {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Euclid n) S]
    [IsManifold (𝓡 n) ∞ S] [SigmaCompactSpace S] [T2Space S] (u : C(S,Circle)) :
    ∃ v : C(S,Circle), ContMDiff (𝓡 n) 𝓘(ℝ,ℂ) ∞ (fun x => (v x : ℂ)) ∧ Nonempty (u.Homotopy v) := by
  let z : C(S,ℂ) := ⟨fun x => u x, continuous_subtype_val.comp u.continuous⟩
  let B (x : S) := Metric.ball (z x) (1/2:ℝ)
  have conv (x : S) : Convex ℝ (B x) := convex_ball _ _
  have loc (x : S) : ∃ c : ℂ, ∀ᶠ y in 𝓝 x, c ∈ B y := by
    refine ⟨z x,?_⟩
    simpa only [B,Metric.mem_ball,dist_comm] using
      (z.continuous.continuousAt (x:=x)).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n:=⊤) (𝓡 n) conv loc
  have avoid {x : S} {w : ℂ} (hw : w ∈ B x) : w ≠ 0 := by
    rintro rfl
    change dist 0 (u x : ℂ) < 1/2 at hw
    simp at hw
    norm_num at hw
  let a : C(S,ℂ) := ⟨f, f.contMDiff.continuous⟩
  let v := angular a (fun x => avoid (hf x))
  have sm : ContMDiff (𝓡 n) 𝓘(ℝ,ℂ) ∞ (fun x => (v x : ℂ)) := by
    intro x
    have h := f.contMDiff.contMDiffAt (x:=x)
    have h₀ : f x ≠ 0 := avoid (hf x)
    exact (((contDiffAt_norm ℝ h₀).contMDiffAt.comp x h).inv₀ (norm_ne_zero_iff.mpr h₀)).smul h
  let seg : C(unitInterval × S,ℂ) :=
    ⟨fun p => (1-p.1.val) • z p.2 + p.1.val • a p.2,by fun_prop⟩
  have hz (p : unitInterval × S) : seg p ≠ 0 :=
    avoid (conv p.2 (Metric.mem_ball_self (by norm_num)) (hf p.2)
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 _))
  refine ⟨v,sm,⟨{ toContinuousMap := angular seg hz
                  map_zero_left := ?_
                  map_one_left := ?_ }⟩⟩
  · intro x
    apply Subtype.ext
    change ‖seg (0,x)‖⁻¹ • seg (0,x) = (u x : ℂ)
    have h₀ : seg (0,x) = (u x : ℂ) := by change (1-(0:ℝ)) • (u x : ℂ) + (0:ℝ) • a x = _; simp
    rw [h₀]
    simp
  · intro x
    apply Subtype.ext
    change ‖seg (1,x)‖⁻¹ • seg (1,x) = ‖a x‖⁻¹ • a x
    have h₁ : seg (1,x) = a x := by change (1-(1:ℝ)) • z x + (1:ℝ) • a x = _; simp
    rw [h₁]

end EmbeddedSurfaces.Geometry.SmoothNormalGauge

namespace EmbeddedSurfaces.Geometry.ProductTube

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
  (D : ProductTube f) {u v : C(S,Circle)}

/-- Evaluate every intermediate gauge in the same embedded tube. -/
def gaugeTrack (H : u.Homotopy v) : (D.unitSection u).Homotopy (D.unitSection v) :=
  (ContinuousMap.Homotopy.refl D.boundary).comp ((ContinuousMap.Homotopy.refl (ContinuousMap.id S)).prodMk H)

open OAI.AlgebraicTopology.VanKampen RimIncidence

theorem gauge_based (H : u.Homotopy v) (x : S) {y : OpenComplement f} (b : Arrow y (D.unitSection u x)) :
    mapBasedLoops (D.unitSection v) (b ▷ .mk ((D.gaugeTrack H).evalAt x)) = mapBasedLoops (D.unitSection u) b := by
  let t := Path.Homotopic.Quotient.mk ((D.gaugeTrack H).evalAt x)
  ext w
  have h := Based.homotopy (D.gaugeTrack H) x (b ▷ t) w
  change mapBasedLoops (D.unitSection u) ((b ▷ t) ▷ t.symm) w = _ at h
  rw [show (b ▷ t) ▷ t.symm = b by simp] at h
  exact h.symm

/-- Rotating a smooth forward tube chart by a smooth gauge preserves the
smoothness of the entire forward chart, including off the zero section. -/
theorem reframe_smooth {n m : ℕ} [ChartedSpace (Euclid n) S] [ChartedSpace (Euclid m) X]
    (hD : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ D.chart)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ,ℂ) ∞ (fun x => (v x : ℂ))) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ (D.reframe v).chart := by
  change ContMDiff _ _ ∞ (fun p : S × ℂ => D.chart (p.1,(v p.1 : ℂ)*p.2))
  apply hD.comp
  apply contMDiff_fst.prodMk
  have mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  exact mul.contMDiff.comp ((hv.comp contMDiff_fst).prodMk_space contMDiff_snd)

end EmbeddedSurfaces.Geometry.ProductTube

namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open Rim RimIncidence OAI.AlgebraicTopology.VanKampen DiskHistory SectionTracks

/-- The actual preliminary section can be represented by a smooth gauge in
any supplied product tube. Its based homomorphism on every surface loop is
the computed collar push-off at the common exterior basepoint. -/
theorem based_normal_smooth {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
    (q : DiskAccess.outside p L (widths a s)) (D : ProductTube (preliminary p L a)) :
    ∃ v : C(surface g,Circle), ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun x => (v x : ℂ)) ∧
      ∃ b : Arrow (DiskWhiskers.base p L a s) (D.unitSection v q.val),
        mapBasedLoops (D.unitSection v) b = DiskPush.based p L a s T q := by
  obtain ⟨u,eu⟩ := based_normal p L a s T q D
  dsimp only at eu
  rw [D.reframe_section] at eu
  obtain ⟨b,hb⟩ := eu
  obtain ⟨v,sm,⟨H⟩⟩ := SmoothNormalGauge.representative (n:=2) u
  exact ⟨v,sm,b ▷ .mk ((D.gaugeTrack H).evalAt q.val),(D.gauge_based H q.val b).trans hb⟩

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor

#print axioms EmbeddedSurfaces.Geometry.SmoothNormalGauge.representative
#print axioms EmbeddedSurfaces.Geometry.ProductTube.gaugeTrack
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_smooth
#print axioms EmbeddedSurfaces.Geometry.ProductTube.gauge_based
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.based_normal_smooth
