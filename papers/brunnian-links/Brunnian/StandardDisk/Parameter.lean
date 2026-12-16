module

public import Brunnian.StandardDisk.Basic

/-!
# Smooth parametrizations of closed disks

On a prescribed closed disk the coordinate extension test gives the
image of a genuine smooth embedding of the whole Euclidean source.
The boundary image is retained as a separate set.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Set Function Topology Manifold
open StandardSphere (pad trim pad_disk pad_boundary pad_trim trim_pad)
open scoped ContDiff Manifold

variable {n m : ℕ} {f : E n → E m} {a : V → V}

theorem disk_compact (hn : n ≤ 10) : IsCompact (disk n) := by
  rw [← pad_disk hn]
  exact (isCompact_closedBall _ _).image (pad n).continuous

theorem pad_mem (hn : n ≤ 10) {x : E n} (hx : x ∈ closed n) : pad n x ∈ disk n :=
  (pad_disk hn).le (mem_image_of_mem _ hx)

theorem trim_mem (hn : n ≤ 10) {x : V} (hx : x ∈ disk n) : trim hn x ∈ closed n := by
  obtain ⟨y,hy,rfl⟩ := (pad_disk hn).ge hx
  rwa [trim_pad]

theorem inverse_extension (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) :
    ∃ b : E m → E n, ContDiff ℝ ∞ b ∧ LeftInvOn b f (closed n) := by
  let b := invFunOn f (closed n)
  have hl : LeftInvOn b f (closed n) :=
    (hf.isEmbedding.injective.injOn).leftInvOn_invFunOn
  have hs : SmoothOn b (f '' closed n) := by
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨U,ho,hu,g,hg,he⟩ := StandardSphere.Normal.inverse_germ hf.isImmersion x
    obtain ⟨W,hw,ow,xw⟩ := mem_nhds_iff.mp he
    obtain ⟨O,oo,eo⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp ow
    refine ⟨U ∩ O,ho.inter oo,⟨hu,eo.ge xw⟩,g,hg.contDiffOn.mono inter_subset_left,?_⟩
    rintro _ ⟨⟨y,hy,rfl⟩,_,hyo⟩
    exact (hl hy).trans (show g (f y) = y from hw (eo.le hyo)).symm
  obtain ⟨B,hB,e⟩ := hs.global_extension
    (((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed)
  exact ⟨B,hB,fun _ hx => (e (mem_image_of_mem _ hx)).trans (hl hx)⟩

theorem realize_embedding (hn : n ≤ 10) (hm : m ≤ 10)
    (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) (maps : MapsTo f (closed n) (closed m)) :
    IsEmb (pad m ∘ f ∘ trim hn) (disk n) (disk m) := by
  obtain ⟨g,hg,hl⟩ := inverse_extension hf
  refine ⟨fun _ hx => pad_mem hm (maps (trim_mem hn hx)),
    .of_contDiff ((pad m).contDiff.comp (hf.contMDiff.contDiff.comp (trim hn).contDiff)),
    pad n ∘ g ∘ trim hm,?_,
    .of_contDiff ((pad n).contDiff.comp (hg.comp (trim hm).contDiff))⟩
  intro x hx
  simp only [comp_apply,trim_pad,hl (trim_mem hn hx),pad_trim hn hx.1]

/-- Extend disk embeddings in Euclidean coordinates, without requiring
the extension off the disk to take values in the target ball. -/
theorem recover_embedding (hn : n < 10) (hm : m ≤ 10)
    (ha : IsEmb a (disk (n+1)) (disk m)) :
    ∃ f : E (n+1) → E m, IsSmoothEmbedding (𝓡 (n+1)) (𝓡 m) ∞ f ∧
      MapsTo f (closed (n+1)) (closed m) ∧
      pad m '' (f '' closed (n+1)) = a '' disk (n+1) ∧
      pad m '' (f '' Metric.sphere 0 1) = a '' sphere n := by
  have hc := disk_compact hn
  obtain ⟨A,hA,eA⟩ := ha.smooth.global_extension hc.isClosed
  obtain ⟨b,hl,hb⟩ := ha.inverse
  obtain ⟨C,hC,eC⟩ := hb.global_extension
    (hc.image_of_continuousOn ha.smooth.continuousOn).isClosed
  let k := trim hm ∘ A ∘ pad (n+1)
  let l := trim hn ∘ C ∘ pad m
  have hk : ContDiff ℝ ∞ k := (trim hm).contDiff.comp (hA.comp (pad (n+1)).contDiff)
  have hL : ContDiff ℝ ∞ l := (trim hn).contDiff.comp (hC.comp (pad m).contDiff)
  have key : EqOn (pad m ∘ k) (a ∘ pad (n+1)) (closed (n+1)) := by
    intro x hx
    change pad m (trim hm (A (pad (n+1) x))) = _
    rw [eA (pad_mem hn hx),pad_trim hm (ha.maps (pad_mem hn hx)).1]
    rfl
  have inv : LeftInvOn l k (closed (n+1)) := by
    intro x hx
    have mem := pad_mem hn hx
    change trim hn (C ((pad m ∘ k) x)) = x
    rw [key hx,comp_apply,eC (mem_image_of_mem _ mem),hl mem,trim_pad]
  obtain ⟨f,hf,hd,hs⟩ := StandardSphere.Normal.disk_extension isOpen_univ
    (subset_univ _) hk.contMDiff.contMDiffOn hL.contMDiff inv
  have im : pad m '' (f '' closed (n+1)) = a '' disk (n+1) := by
    unfold closed
    rw [hd,← pad_disk hn,← image_comp,← image_comp]
    exact image_congr key
  refine ⟨f,hf,?_,im,?_⟩
  · intro x hx
    have mem := (im.le.trans ha.maps.image_subset) (mem_image_of_mem _ (mem_image_of_mem f hx))
    simpa only [trim_pad] using trim_mem hm mem
  · rw [hs,← pad_boundary hn,← image_comp,← image_comp]
    exact image_congr (key.mono Metric.sphere_subset_closedBall)

end Brunnian.StandardDisk
