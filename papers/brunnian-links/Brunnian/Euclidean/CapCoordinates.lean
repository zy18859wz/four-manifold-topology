module

public import Brunnian.Euclidean.NormalDisk
public import Brunnian.Euclidean.ProductTube
public import Brunnian.Branched.Power
public import Brunnian.Units.Meridian

/-!
# Open product coordinates on the cap

The solid cap uses the first two real coordinates for the normal disk.
The interior has a smooth parametrization by a two-sphere and a full
complex plane. The zero section is the prescribed sphere, pointwise.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean.CapCoordinates
open Set Function Topology Appendix StandardSphere KnotUnits Stereo NormalDisk
open scoped ContDiff Manifold

def pair : ℂ →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 ![z.re,z.im]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro r a; ext i; fin_cases i <;> simp }

def back : V →L[ℝ] V := (pad 3).comp Cylinder.tail

def c (x : S 2 × ℂ) : V := Cylinder.join (pair (pack x.2),x.1.val)

theorem core (u : S 2) : c (u,0) = Stereo.span (point u) := by
  rw [Stereo.span_boundary (point_mem (by decide) u)]
  change pt (pack 0).re (pack 0).im _ _ _ = _
  rw [pack_zero]
  rfl

@[simp] theorem coord (x : S 2 × ℂ) : normalCoord (c x) = pack x.2 := rfl

@[simp] theorem base (x : S 2 × ℂ) : back (c x) = point x.1 := by
  rw [back,ContinuousLinearMap.comp_apply,c,Cylinder.tail_join]
  rfl

theorem tail_square (x : V) : ‖Cylinder.tail x‖^2 = squareSum 2 5 x := by
  rw [EuclideanSpace.norm_sq_eq,squareSum25,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem inside (x : V) :
    x ∈ int4 cap ↔ x ∈ plane 5 ∧ ‖normalCoord x‖^2 < 1 ∧ ‖Cylinder.tail x‖^2 = 1 := by
  rw [tail_square,← Complex.normSq_eq_norm_sq,← Branched.square_normal]
  constructor
  · intro h
    have hx := inside_subset h
    refine ⟨hx.1,hx.2.1.lt_of_ne (fun e => ?_),hx.2.2⟩
    have z : x ∈ seam := ⟨hx.1,e,hx.2.2⟩
    rw [← standard_round_inputs.capFace] at z
    exact z.2 h
  · rintro ⟨hp,hn,ht⟩
    have h : x ∈ cap := ⟨hp,hn.le,ht⟩
    by_contra a
    have b : x ∈ bd4 cap := ⟨h,a⟩
    rw [standard_round_inputs.capFace] at b
    exact hn.ne b.2.1

theorem image : range c = int4 cap := by
  ext x
  rw [inside]
  constructor
  · rintro ⟨y,rfl⟩
    rw [coord,c,Cylinder.tail_join]
    exact ⟨pt_plane _ _ _ _ _,pack_lt _,by simp⟩
  · rintro ⟨hx,hz,hy⟩
    have hv : Cylinder.tail x ∈ Metric.sphere (0:E 3) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      nlinarith [norm_nonneg (Cylinder.tail x)]
    refine ⟨(⟨Cylinder.tail x,hv⟩,unroll (normalCoord x)),?_⟩
    change Cylinder.join (pair (pack (unroll _)),Cylinder.tail x) = _
    rw [inverse_right hz]
    exact unpack hx

theorem emb : IsEmbedding c := by
  have a := (IsEmbedding.subtypeVal (p := fun z : E 3 => z ∈ Metric.sphere 0 1)).prodMap
    NormalDisk.emb
  have h : IsEmbedding (fun y : E 3 × ℂ => Cylinder.join (pair y.2,y.1)) :=
    IsEmbedding.of_leftInverse (f := fun z => (Cylinder.tail z,normalCoord z))
      (fun y => Prod.ext (Cylinder.tail_join _) rfl)
      (Cylinder.tail.continuous.prodMk Branched.coord_smooth.continuous)
      (Cylinder.join.continuous.comp ((pair.continuous.comp continuous_snd).prodMk continuous_fst))
  exact h.comp a

theorem smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,V) ∞ c := by
  have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,E 3) ∞
      (fun x : S 2 × ℂ => x.1.val) := by
    let _ : Fact (Module.finrank ℝ (E 3) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_coe_sphere.comp contMDiff_fst
  exact Cylinder.join.contDiff.contMDiff.comp
    ((pair.contDiff.contMDiff.comp (NormalDisk.smooth.contMDiff.comp contMDiff_snd)).prodMk_space h)

def realization : Realization ((𝓡 2).prod 𝓘(ℝ,ℂ)) (S 2 × ℂ) (int4 cap) where
  c := c
  emb := emb
  image := image
  smooth := smooth
  retract x := by
    let h : 2 < 10 := by decide
    let U := back ⁻¹' radialDomain h ∩ normalCoord ⁻¹' {z : ℂ | ‖z‖^2 < 1}
    have op : IsOpen U := ((radial_open h).preimage back.continuous).inter
      (open_disk.preimage Branched.coord_smooth.continuous)
    have a : c x ∈ U := by
      change back (c x) ∈ radialDomain h ∧ ‖normalCoord (c x)‖^2 < 1
      rw [base,coord]
      exact ⟨point_radial h _,pack_lt _⟩
    refine ⟨U,op,a,fun y => (radial h x.1 (back y),unroll (normalCoord y)),?_,?_⟩
    · exact ((radial_smooth h _).comp (back.contDiff.contMDiff.contMDiffOn (s := U))
        (fun _ hy => hy.1)).prodMk (smooth_inverse.contMDiffOn.comp
          (Branched.coord_smooth.contMDiff.contMDiffOn (s := U)) (fun _ hy => hy.2))
    · intro y _
      dsimp only
      rw [base,coord,radial_point,inverse_left]

end Brunnian.Euclidean.CapCoordinates
