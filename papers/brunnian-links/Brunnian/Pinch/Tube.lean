module

public import Brunnian.Pinch.Strip
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A transverse chart for a round component

Two bounded open coordinates change axial position and radius.
The sphere coordinate is an inverse stereographic chart. This
parametrizes an open set meeting exactly the chosen component.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

variable {n m : ℕ}

def compressHomeo : ℝ ≃ₜ ↥(Ioo (-1 : ℝ) 1) :=
  let e := (orderIsoIooNegOneOne ℝ).toHomeomorph
  (Homeomorph.addRight (e.symm ⟨0,by simp⟩)).trans e

def compress (s : ℝ) : ℝ := (compressHomeo s).val

theorem compress_embedding : IsOpenEmbedding compress :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp compressHomeo.isOpenEmbedding

theorem compress_continuous : Continuous compress := compress_embedding.continuous

@[simp] theorem compress_zero : compress 0 = 0 := by
  simp [compress,compressHomeo]

theorem compress_mono : StrictMono compress := by
  intro a b h
  exact (orderIsoIooNegOneOne ℝ).strictMono (add_lt_add_left h _)

@[simp] theorem compress_eq_zero {s : ℝ} : compress s = 0 ↔ s = 0 := by
  rw [← compress_zero,compress_mono.injective.eq_iff]
  simp

theorem compress_bound (s : ℝ) : |compress s| < 1 := abs_lt.mpr (compressHomeo s).property

theorem radius_pos (w : ℝ) : 0 < 1 - compress w :=
  sub_pos.mpr (compressHomeo w).property.2

def radius (w : ℝ) : Ioi (0 : ℝ) := ⟨1 - compress w,radius_pos w⟩

theorem radius_embedding : IsOpenEmbedding radius := by
  apply IsOpenEmbedding.of_comp radius isOpen_Ioi.isOpenEmbedding_subtypeVal
  exact (Homeomorph.subLeft 1).isOpenEmbedding.comp compress_embedding

def ray (u : E n) : E (n+1) := ((planeChart n).symm u).val

@[simp] theorem ray_norm (u : E n) : ‖ray u‖ = 1 :=
  norm_eq_of_mem_sphere ((planeChart n).symm u)

def tubeVector (n : ℕ) (p : E n × ℝ) : E (n+1) := (1 - compress p.2) • ray p.1

theorem tubeVector_embedding (n : ℕ) : IsOpenEmbedding (tubeVector n) := by
  have hv : IsOpenEmbedding ((↑) : ↥({0}ᶜ : Set (E (n+1))) → E (n+1)) :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  exact hv.comp ((homeomorphUnitSphereProd (E (n+1))).symm.isOpenEmbedding.comp
    ((planeChart_embedding n).prodMap radius_embedding))

/-- The first transverse coordinate points toward decreasing horizontal
coordinates. The second points toward smaller spheres. -/
def tube (n : ℕ) (i : Fin m) (p : E n × ℝ × ℝ) : Space n :=
  (center i - compress p.2.1,tubeVector n (p.1,p.2.2))

theorem tube_embedding (n : ℕ) (i : Fin m) : IsOpenEmbedding (tube n i) := by
  let s : E n × ℝ × ℝ ≃ₜ ℝ × E n × ℝ :=
    (Homeomorph.prodAssoc _ _ _).symm.trans
      (((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl ℝ)).trans
        (Homeomorph.prodAssoc _ _ _))
  have ha := (Homeomorph.subLeft (center i)).isOpenEmbedding.comp compress_embedding
  exact (ha.prodMap (tubeVector_embedding n)).comp s.isOpenEmbedding

@[simp] theorem tube_fst (i : Fin m) (u : E n) (v w : ℝ) :
    (tube n i (u,v,w)).1 = center i - compress v := rfl

@[simp] theorem tube_norm (i : Fin m) (u : E n) (v w : ℝ) :
    ‖(tube n i (u,v,w)).2‖ = 1 - compress w := by
  change ‖(1 - compress w) • ray u‖ = _
  rw [norm_smul, ray_norm, mul_one, Real.norm_eq_abs, abs_of_pos (radius_pos w)]

theorem tube_near (i : Fin m) (u : E n) (v w : ℝ) :
    |(tube n i (u,v,w)).1 - center i| < 1 := by
  rw [tube_fst,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact compress_bound v

theorem tube_outside (i : Fin m) (u : E n) (v w : ℝ) :
    (↑(tube n i (u,v,w)) : OnePoint (Space n)) ∈ outside n m ↔ (v,w) ≠ (0,0) := by
  rw [mem_outside]
  constructor
  · rintro h e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h i (by simp) (by simp)
  intro h j he ht
  have hij : i = j := center_unique (tube_near i u v w) (by simp [he])
  subst j
  rw [tube_fst] at he
  rw [tube_norm] at ht
  exact h (Prod.ext (compress_eq_zero.mp (by linarith)) (compress_eq_zero.mp (by linarith)))

def chart (n : ℕ) (i : Fin m) : E n × ℝ × ℝ → S (n+2) := affine n ∘ tube n i

theorem chart_embedding (n : ℕ) (i : Fin m) : IsOpenEmbedding (chart n i) :=
  (onePointSpace n).isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp (tube_embedding n i))

theorem chart_flat (n : ℕ) (i : Fin m) (u : E n) (p : ℝ × ℝ) :
    chart n i (u,p) ∈ (roundLink n m).support ↔ p = 0 := by
  apply not_iff_not.mp
  exact (outside_iff _).symm.trans (tube_outside i u p.1 p.2)

theorem chart_center (n : ℕ) (i : Fin m) :
    chart n i (0,0) ∈ (roundLink n m).component i := by
  rw [roundLink_component]
  exact ⟨ray (0 : E n),mem_sphere_zero_iff_norm.mpr (ray_norm _),by
    simp [chart,tube,tubeVector,roundDisk]⟩

end Brunnian.Pinch
