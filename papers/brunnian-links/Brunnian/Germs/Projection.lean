module

public import Brunnian.Germs.Determinants
public import Brunnian.Partner.Openness

/-!
# Reading differential signs in a coordinate patch

Every cutting chart has smooth tube coordinates near its center.
At a pole, deleting the redundant radial coordinate leaves two
ordinary two-by-two determinants. The scale factor accommodates
a closed ball inside the hemisphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

variable {X : Four} {K : Tubed X} {b : V → V} {s : ℝ}

theorem write_zero : write 0 = 0 := by funext i; fin_cases i <;> rfl

theorem smooth_open {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (h : SmoothOn f U) (op : IsOpen U) : ContDiffOn ℝ ∞ f U := by
  intro x hx
  obtain ⟨W,o,m,g,k,e⟩ := h x hx
  apply ContDiffAt.contDiffWithinAt
  exact (k.contDiffAt (o.mem_nhds m)).congr_of_eventuallyEq
    (((op.inter o).eventually_mem ⟨hx,m⟩).mono fun _ hy => e hy)

theorem zero_disk : (0 : V) ∈ disk 4 := ⟨fun _ _ => rfl,by norm_num [sq4]⟩

theorem in_tube_exists (hb : IsEmb b (disk 4) X.pts) (k : CutsDisk K b) :
    ∃ f, InTube K b f := by
  obtain ⟨T,op,z,w⟩ := small_disk
  obtain ⟨A,a,h⟩ := K.emb.open_inside X.manifold
  have h₀ : b 0 ∈ K.knot := (k 0 zero_disk).mpr ⟨rfl,rfl⟩
  have hit : b 0 ∈ A := (h.le (image_mono (Round.belt_inside standard_shapes.capFace) h₀)).2
  have smooth := hb.smooth.comp (.of_contDiff write_smooth) w
  let U := T ∩ (b ∘ write) ⁻¹' A
  have u : IsOpen U := smooth.continuousOn.isOpen_inter_preimage op a
  have hu : (0 : Space) ∈ U := ⟨z,by simpa [mem_preimage,write_zero]⟩
  have m : MapsTo (b ∘ write) U (K.tube '' cap) := by
    intro y hy
    exact image_mono inside_subset (h.ge ⟨hb.maps (w hy.1),hy.2⟩)
  obtain ⟨g,l,gs⟩ := K.emb.inverse
  refine ⟨g ∘ b ∘ write,U,u,hu,smooth_open (gs.comp (smooth.mono inter_subset_left) m) u,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := m hx
  change g ((b ∘ write) x) ∈ cap ∧ K.tube (g ((b ∘ write) x)) = (b ∘ write) x
  rw [← e,l hy]
  exact ⟨hy,rfl⟩

theorem direct_iff_all (hb : IsEmb b (disk 4) X.pts) (k : CutsDisk K b) :
    DirectBall s K b ↔ ∀ f, InTube K b f → Signs s f := by
  constructor
  · rintro ⟨_,g,p,q⟩ f h
    exact (p.signs h s).mp q
  · intro h
    obtain ⟨f,e⟩ := in_tube_exists hb k
    exact ⟨k,f,e,h f e⟩

def project : V →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((2*x 0,2*x 1),(2*x 3,2*x 4))
      map_add' := by intro x y; ext <;> simp [mul_add]
      map_smul' := by intro r x; ext <;> simp <;> ring }

theorem project_apply (x : V) :
    project x = ((2*x 0,2*x 1),(2*x 3,2*x 4)) := rfl

theorem project_center {f : Space → V} (h : f 0 = pt 0 0 s 0 0) : (project ∘ f) 0 = 0 := by
  simp [h,project_apply,pt]

theorem project_normal {f : Space → V} (d : DifferentiableAt ℝ f 0) :
    determinant (normal (fderiv ℝ (project ∘ f) 0)) = 4 * normalDet f := by
  rw [(project.hasFDerivAt.comp _ d.hasFDerivAt).fderiv]
  change 2 * fderiv ℝ f 0 n₁ 0 * (2 * fderiv ℝ f 0 n₂ 1) -
    2 * fderiv ℝ f 0 n₂ 0 * (2 * fderiv ℝ f 0 n₁ 1) = _
  unfold normalDet
  ring

theorem project_tangent {f : Space → V} (d : DifferentiableAt ℝ f 0)
    (h : f 0 = pt 0 0 s 0 0) (hs : s^2 = 1) :
    determinant (tangent (fderiv ℝ (project ∘ f) 0)) = 4 * (s * surfaceDet f) := by
  rw [(project.hasFDerivAt.comp _ d.hasFDerivAt).fderiv,surfaceDet,h,area]
  change 2 * fderiv ℝ f 0 t₁ 3 * (2 * fderiv ℝ f 0 t₂ 4) -
    2 * fderiv ℝ f 0 t₂ 3 * (2 * fderiv ℝ f 0 t₁ 4) = _
  simp only [show pt 0 0 s 0 0 2 = s by rfl,show pt 0 0 s 0 0 3 = 0 by rfl,
    show pt 0 0 s 0 0 4 = 0 by rfl,zero_mul,sub_zero,add_zero,← mul_assoc s s,← pow_two s,hs]
  ring

theorem project_signs {f : Space → V} (d : DifferentiableAt ℝ f 0)
    (h : f 0 = pt 0 0 s 0 0) (hs : s^2 = 1) :
    Signs s f ↔ 0 < determinant (normal (fderiv ℝ (project ∘ f) 0)) ∧
      0 < determinant (tangent (fderiv ℝ (project ∘ f) 0)) := by
  rw [project_normal d,project_tangent d h hs]
  simp [Signs]

end Brunnian.Germs
