module

public import Brunnian.StandardSphere.Embedding
public import Brunnian.StandardSphere.DiskExtension

/-!
# Closed disks in a round sphere

The two notions of a smooth disk give precisely the same images with
the same boundary subsets. The construction works for arbitrary disk
and sphere dimensions that fit in the coordinate space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology Filter Manifold
open scoped ContDiff Manifold

variable {d n m : ℕ} {f : E d → S m} {a b : V → V}

theorem pad_disk (hd : d ≤ 10) : pad d '' Metric.closedBall 0 1 = disk d := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    refine ⟨pad_plane _,?_⟩
    rw [← norm_sq_trim hd,trim_pad]
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
  · intro y hy
    refine ⟨trim hd y,?_,pad_trim hd hy.1⟩
    rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_trim,one_pow]
    exact hy.2

theorem pad_boundary (hn : n < 10) : pad (n+1) '' Metric.sphere 0 1 = sphere n := by
  rw [← full hn]
  change _ = range (pad (n+1) ∘ (Subtype.val : S n → E (n+1)))
  rw [range_comp,Subtype.range_coe]

theorem disk_images (hn : n < 10) {k : E (n+1) → S m}
    (h : EqOn (a ∘ pad (n+1)) (point ∘ k) (Metric.closedBall 0 1)) :
    point '' (k '' Metric.closedBall 0 1) = a '' disk (n+1) ∧
    point '' (k '' Metric.sphere 0 1) = a '' sphere n := by
  rw [← pad_disk hn,← pad_boundary hn,← image_comp,← image_comp,← image_comp,← image_comp]
  exact ⟨image_congr h.symm,image_congr (h.symm.mono Metric.sphere_subset_closedBall)⟩

theorem disk_inverse_germs (hf : IsSmoothEmbedding (𝓡 d) (𝓡 m) ∞ f)
    (hb : ∀ x ∈ Metric.closedBall 0 1, b (point (f x)) = pad d x) :
    GermSmooth b (f '' Metric.closedBall 0 1) := by
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨U,ho,hu,g,hg,hl⟩ := Normal.inverse_germ hf.isImmersion x
  obtain ⟨W,hw,ow,xw⟩ := mem_nhds_iff.mp hl
  obtain ⟨V,ov,ev⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp ow
  refine ⟨U ∩ V,ho.inter ov,⟨hu,ev.ge xw⟩,pad d ∘ g,
    (pad d).contDiff.contMDiff.comp_contMDiffOn (hg.mono inter_subset_left),?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,_,hv⟩
  rw [comp_apply,comp_apply,hb y hy,show g (f y) = y from hw (ev.le hv)]

/-- Restrict a smooth embedding, retaining every point of its parametrization. -/
theorem realize_disk_exact (hn : n < 10) (hm : m < 10) {k : E (n+1) → S m}
    (hk : IsSmoothEmbedding (𝓡 (n+1)) (𝓡 m) ∞ k) :
    ∃ a, IsEmb a (disk (n+1)) (sphere m) ∧
      (∀ x, a (pad (n+1) x) = point (k x)) ∧
      point '' (k '' Metric.closedBall 0 1) = a '' disk (n+1) ∧
      point '' (k '' Metric.sphere 0 1) = a '' sphere n := by
  let a := point ∘ k ∘ trim hn
  have key (x : E (n+1)) : a (pad (n+1) x) = point (k x) := by
    simp [a]
  have hs : ContDiff ℝ ∞ a :=
    ((point_smooth m).comp (hk.contMDiff.comp (trim hn).contDiff.contMDiff)).contDiff
  have inj : InjOn a (disk (n+1)) := by
    intro x hx y hy eq
    have e := hk.isEmbedding.injective (point_inj hm eq)
    exact (pad_trim hn hx.1).symm.trans ((congrArg (pad (n+1)) e).trans (pad_trim hn hy.1))
  let b := invFunOn a (disk (n+1))
  have hl : LeftInvOn b a (disk (n+1)) := inj.leftInvOn_invFunOn
  have im := disk_images (a := a) (k := k) hn (fun x _ => key x)
  refine ⟨a,⟨fun _ _ => point_mem hm _,.of_contDiff hs,b,hl,?_⟩,key,im⟩
  rw [← im.1,← germs_iff hm]
  apply disk_inverse_germs hk
  intro x hx
  rw [← key]
  exact hl ((pad_disk hn).le (mem_image_of_mem _ hx))

/-- Restrict a smooth embedding of the whole domain to the unit disk. -/
theorem realize_disk (hn : n < 10) (hm : m < 10) {k : E (n+1) → S m}
    (hk : IsSmoothEmbedding (𝓡 (n+1)) (𝓡 m) ∞ k) :
    ∃ a, IsEmb a (disk (n+1)) (sphere m) ∧
      point '' (k '' Metric.closedBall 0 1) = a '' disk (n+1) ∧
      point '' (k '' Metric.sphere 0 1) = a '' sphere n := by
  obtain ⟨a,ha,_,h⟩ := realize_disk_exact hn hm hk
  exact ⟨a,ha,h⟩

/-- Recover an embedding of the entire Euclidean space with the prescribed
closed disk and boundary images. -/
theorem recover_disk (hn : n < 10) (hm : m < 10)
    (ha : IsEmb a (disk (n+1)) (sphere m)) :
    ∃ k : E (n+1) → S m, IsSmoothEmbedding (𝓡 (n+1)) (𝓡 m) ∞ k ∧
      point '' (k '' Metric.closedBall 0 1) = a '' disk (n+1) ∧
      point '' (k '' Metric.sphere 0 1) = a '' sphere n := by
  have hc : IsCompact (disk (n+1)) := by
    rw [← pad_disk hn]
    exact (isCompact_closedBall _ _).image (pad (n+1)).continuous
  obtain ⟨A,sA,hA⟩ := ha.smooth.global_extension hc.isClosed
  obtain ⟨b,hl,sb⟩ := ha.inverse
  obtain ⟨B,sB,hB⟩ := sb.global_extension
    (hc.image_of_continuousOn ha.smooth.continuousOn).isClosed
  have mem (x : E (n+1)) (hx : x ∈ Metric.closedBall 0 1) : pad (n+1) x ∈ disk (n+1) :=
    (pad_disk hn).le (mem_image_of_mem _ hx)
  have val (x : E (n+1)) (hx : x ∈ Metric.closedBall 0 1) :
      ∃ y : S m, point y = a (pad (n+1) x) := (full hm).ge (ha.maps (mem x hx))
  obtain ⟨base,_⟩ := val 0 (Metric.mem_closedBall_self zero_le_one)
  let p := A ∘ pad (n+1)
  let U := p ⁻¹' radialDomain hm
  let f := radial hm base ∘ p
  let g := trim hn ∘ B ∘ @point m
  have sp : ContDiff ℝ ∞ p := sA.comp (pad (n+1)).contDiff
  have ho : IsOpen U := (radial_open hm).preimage sp.continuous
  have sub : Metric.closedBall 0 1 ⊆ U := by
    intro x hx
    obtain ⟨y,hy⟩ := val x hx
    change A (pad (n+1) x) ∈ radialDomain hm
    rw [hA (mem x hx),← hy]
    exact point_radial hm _
  have hf : ContMDiffOn (𝓡 (n+1)) (𝓡 m) ∞ f U :=
    (radial_smooth hm base).comp sp.contMDiff.contMDiffOn (fun _ hx => hx)
  have hg : ContMDiff (𝓡 m) (𝓡 (n+1)) ∞ g :=
    (trim hn).contDiff.contMDiff.comp (sB.contMDiff.comp (point_smooth m))
  have key (x : E (n+1)) (hx : x ∈ Metric.closedBall 0 1) :
      point (f x) = a (pad (n+1) x) := by
    obtain ⟨y,hy⟩ := val x hx
    change point (radial hm base (A (pad (n+1) x))) = _
    rw [hA (mem x hx),← hy,radial_point]
  have inv : LeftInvOn g f (Metric.closedBall 0 1) := by
    intro x hx
    change trim hn (B (point (f x))) = x
    rw [key x hx,hB (mem_image_of_mem a (mem x hx)),hl (mem x hx),trim_pad]
  obtain ⟨k,hk,hd,hs⟩ := Normal.disk_extension ho sub hf hg inv
  refine ⟨k,hk,?_⟩
  rw [hd,hs]
  exact disk_images hn (fun x hx => (key x hx).symm)

/-- Characterization retaining a specified image and a specified boundary. -/
theorem disk_iff (hn : n < 10) (hm : m < 10) (D C : Region) :
    (∃ a, IsEmb a (disk (n+1)) (sphere m) ∧ a '' disk (n+1) = D ∧ a '' sphere n = C) ↔
    ∃ k : E (n+1) → S m, IsSmoothEmbedding (𝓡 (n+1)) (𝓡 m) ∞ k ∧
      point '' (k '' Metric.closedBall 0 1) = D ∧ point '' (k '' Metric.sphere 0 1) = C := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    exact recover_disk hn hm ha
  · rintro ⟨k,hk,rfl,rfl⟩
    obtain ⟨a,ha,hd,hs⟩ := realize_disk hn hm hk
    exact ⟨a,ha,hd.symm,hs.symm⟩

end Brunnian.StandardSphere
