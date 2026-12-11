import SurfaceConcordance.RaisedDifferentialIdentity
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Smooth oriented chart expressions and local inverses on the interior
of the cylinders. The coordinate order in the target is space, height, time. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Geometric Raised Set Topology Filter
open scoped Manifold ContDiff

theorem smooth_extract {n m : ℕ} (i : Fin n → Fin m) :
    ContMDiff 𝓘(ℝ,Fin m → ℝ) (𝓡 n) ∞
      (fun u : Fin m → ℝ => (WithLp.toLp 2 (fun j : Fin n => u (i j)) : Euc n)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have a : ContDiff ℝ ∞ (fun u : Fin m → ℝ => fun j => u (i j)) := by
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ∞ (fun u : Fin m → ℝ => u (i j))
    fun_prop
  exact (e.toContinuousLinearMap.contDiff.comp a).contMDiff

theorem smooth_time {n : ℕ} (i : Fin n) (u : Fin n → ℝ) (h : 0 < u i ∧ u i < 1) :
    ContMDiffAt 𝓘(ℝ,Fin n → ℝ) (𝓡∂ 1) ∞
      (fun v => projIcc 0 1 zero_le_one (v i)) u := by
  have a : ContDiff ℝ ∞ (fun v : Fin n → ℝ => v i) := by fun_prop
  exact (contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds h.1 h.2)).comp u
    a.contMDiff.contMDiffAt

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)

theorem smooth_source (p : S × I) (ht : 0 < p.2 ∧ p.2 < 1) :
    ContMDiffAt 𝓘(ℝ,SheetSpace) (cyl 2) ∞ (sourcePoint o p) (sourceCoord o p) := by
  refine ContMDiffAt.prodMk ?_ (smooth_time (Fin.last 2) (sourceCoord o p) ht)
  let e := positiveChart o p.1
  have a := contMDiffAt_symm_of_mem_maximalAtlas
    (o.compatible (positiveChart_spec o p.1).1) (e.map_source (positiveChart_spec o p.1).2)
  exact a.comp_of_eq (smooth_extract (n:=2) (m:=3) Fin.castSucc (sourceCoord o p))
    (by ext j; simp [sourceCoord,e])

theorem smooth_coords (p : S × I) :
    ContMDiffAt (cyl 2) 𝓘(ℝ,SheetSpace) ∞ (coordinatesFrom o p) p := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last => exact (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
  | cast j =>
    simp only [coordinatesFrom,Fin.lastCases_castSucc]
    have a := contMDiffAt_of_mem_maximalAtlas
      (o.compatible (positiveChart_spec o p.1).1) (positiveChart_spec o p.1).2
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 2 => ℝ) j).contMDiff.contMDiffAt.comp p
      (a.comp p contMDiffAt_fst)

def targetCoords (x : X) (p : (X × ℝ) × I) : CommonSpace :=
  Fin.lastCases (p.2 : ℝ) (Fin.lastCases p.1.2 (fun j => positiveChart w x p.1.1 j))

def targetPoint (x : X) (v : CommonSpace) : (X × ℝ) × I :=
  (((positiveChart w x).symm (WithLp.toLp 2 (fun j => v j.castSucc.castSucc)),
     v (Fin.last 4).castSucc), projIcc 0 1 zero_le_one (v (Fin.last 5)))

theorem smooth_target (p : (X × ℝ) × I) :
    ContMDiffAt raisedTrackModel 𝓘(ℝ,CommonSpace) ∞ (targetCoords w p.1.1) p := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last => exact (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
  | cast i =>
    simp only [targetCoords,Fin.lastCases_castSucc]
    induction i using Fin.lastCases with
    | last => exact (contMDiff_snd.comp contMDiff_fst).contMDiffAt
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      have a := contMDiffAt_of_mem_maximalAtlas
        (w.compatible (positiveChart_spec w p.1.1).1) (positiveChart_spec w p.1.1).2
      exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 4 => ℝ) j).contMDiff.contMDiffAt.comp p
        (a.comp p (contMDiff_fst.comp contMDiff_fst).contMDiffAt)

theorem smooth_inverse (p : (X × ℝ) × I) (ht : 0 < p.2 ∧ p.2 < 1) :
    ContMDiffAt 𝓘(ℝ,CommonSpace) raisedTrackModel ∞ (targetPoint w p.1.1)
      (targetCoords w p.1.1 p) := by
  have ht' : 0 < targetCoords w p.1.1 p (Fin.last 5) ∧ targetCoords w p.1.1 p (Fin.last 5) < 1 := ht
  have h : ContDiff ℝ ∞ (fun u : CommonSpace => u (Fin.last 4).castSucc) := by fun_prop
  refine ContMDiffAt.prodMk (ContMDiffAt.prodMk ?_ h.contMDiff.contMDiffAt)
    (smooth_time (Fin.last 5) _ ht')
  let e := positiveChart w p.1.1
  have a := contMDiffAt_symm_of_mem_maximalAtlas
    (w.compatible (positiveChart_spec w p.1.1).1) (e.map_source (positiveChart_spec w p.1.1).2)
  exact a.comp_of_eq (smooth_extract (n:=4) (m:=6) (fun j => j.castSucc.castSucc) _)
    (by ext j; simp [targetCoords,e])

theorem target_left (p : (X × ℝ) × I) :
    targetPoint w p.1.1 (targetCoords w p.1.1 p) = p := by
  apply Prod.ext
  · refine Prod.ext ?_ rfl
    change (positiveChart w p.1.1).symm _ = p.1.1
    convert (positiveChart w p.1.1).left_inv (positiveChart_spec w p.1.1).2 using 2
    ext j
    simp [targetCoords]
  · change projIcc 0 1 zero_le_one (p.2 : ℝ) = p.2
    simp

theorem target_right (p : (X × ℝ) × I) (ht : 0 < p.2 ∧ p.2 < 1) :
    targetCoords w p.1.1 ∘ targetPoint w p.1.1 =ᶠ[𝓝 (targetCoords w p.1.1 p)] id := by
  let e := positiveChart w p.1.1
  let a : CommonSpace → Euc 4 := fun v => WithLp.toLp 2 (fun j => v j.castSucc.castSucc)
  have ha : Continuous a := (smooth_extract (m:=6) (n:=4) (fun j => j.castSucc.castSucc)).continuous
  have ea : a (targetCoords w p.1.1 p) = e p.1.1 := by ext j; simp [a,e,targetCoords]
  have he : a (targetCoords w p.1.1 p) ∈ e.target :=
    ea ▸ e.map_source (positiveChart_spec w p.1.1).2
  have hu : Icc (0:ℝ) 1 ∈ 𝓝 (targetCoords w p.1.1 p (Fin.last 5)) :=
    Icc_mem_nhds ht.1 ht.2
  filter_upwards [(e.open_target.preimage ha).mem_nhds he,
    (continuous_apply (Fin.last 5)).continuousAt.preimage_mem_nhds hu] with v hv htv
  have h : e (e.symm (a v)) = a v := e.right_inv hv
  have time : (projIcc 0 1 zero_le_one (v (Fin.last 5)) : ℝ) = v (Fin.last 5) := by
    rw [projIcc_of_mem zero_le_one htv]
  funext i
  induction i using Fin.lastCases with
  | last => exact time
  | cast i =>
    simp only [Function.comp_apply,targetCoords,Fin.lastCases_castSucc,id_eq]
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      exact congrArg (fun b : Euc 4 => b j) h

end SurfaceConcordance.Jet
