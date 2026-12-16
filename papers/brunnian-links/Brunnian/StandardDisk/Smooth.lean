module

public import Brunnian.StandardDisk.Basic

/-!
# Smoothness up to the disk boundary

The local extension test agrees with a single global smooth extension
of the coordinate functions. The extension need only have values in
the target disk on the prescribed source disk.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Set Function Topology
open StandardSphere (pad trim pad_disk)
open scoped ContDiff

section Extension
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {X : Set G}

/-- Smoothness by local extension around each point of a Euclidean subset. -/
def LocallySmooth (f : X → H) : Prop :=
  ∀ x : X, ∃ U : Set G, IsOpen U ∧ x.val ∈ U ∧
    ∃ F : G → H, ContDiffOn ℝ ∞ F U ∧ ∀ y : X, y.val ∈ U → F y.val = f y

variable {f : X → H} {F : G → H}

theorem LocallySmooth.of_extension (hF : ContDiff ℝ ∞ F) (he : ∀ y : X, F y.val = f y) :
    LocallySmooth f :=
  fun _ => ⟨univ,isOpen_univ,trivial,F,hF.contDiffOn,fun y _ => he y⟩

theorem LocallySmooth.extension [FiniteDimensional ℝ G] (h : LocallySmooth f)
    (hX : IsClosed X) : ∃ F : G → H, ContDiff ℝ ∞ F ∧ ∀ y : X, F y.val = f y := by
  let k := extend Subtype.val f (fun _ => 0)
  have eq (x : X) : k x.val = f x := Subtype.val_injective.extend_apply _ _ x
  have hs : SmoothOn k X := by
    intro x hx
    obtain ⟨U,ho,hu,l,hl,e⟩ := h ⟨x,hx⟩
    exact ⟨U,ho,hu,l,hl,fun y hy => (eq ⟨y,hy.1⟩).trans (e ⟨y,hy.1⟩ hy.2).symm⟩
  obtain ⟨F,hF,he⟩ := hs.global_extension hX
  exact ⟨F,hF,fun y => (he y.property).trans (eq y)⟩

end Extension

variable {n m : ℕ} {f : B n → B m} {g : B m → B n} {a b : V → V}

def Smooth (f : B n → B m) : Prop := LocallySmooth (Subtype.val ∘ f)

/-- Both directions are smooth up to the entire boundary. -/
def Diffeomorphism (e : B n ≃ₜ B m) : Prop := Smooth e ∧ Smooth e.symm

theorem smooth_extension_iff :
    Smooth f ↔ ∃ F : E n → E m, ContDiff ℝ ∞ F ∧ ∀ y : B n, F y.val = (f y).val :=
  ⟨fun h => LocallySmooth.extension h Metric.isClosed_closedBall,
    fun ⟨_,hF,he⟩ => LocallySmooth.of_extension hF he⟩

theorem Smooth.continuous (h : Smooth f) : Continuous f := by
  obtain ⟨F,hF,he⟩ := smooth_extension_iff.mp h
  rw [IsEmbedding.subtypeVal.continuous_iff,
    show Subtype.val ∘ f = F ∘ Subtype.val from (funext he).symm]
  exact hF.continuous.comp continuous_subtype_val

theorem smooth_iff (hn : n ≤ 10) (hm : m ≤ 10)
    (h : ∀ x, a (point x) = point (f x)) :
    Smooth f ↔ SmoothOn a (disk n) := by
  rw [smooth_extension_iff]
  constructor
  · rintro ⟨F,hF,he⟩
    have hs : ContDiff ℝ ∞ (pad m ∘ F ∘ trim hn) :=
      (pad m).contDiff.comp (hF.comp (trim hn).contDiff)
    apply (SmoothOn.of_contDiff hs).congr
    intro x hx
    obtain ⟨y,rfl⟩ := (full hn).ge hx
    rw [comp_apply,comp_apply,trim_point,he,h]
    rfl
  · intro ha
    have hc : IsClosed (disk n) := by
      rw [← pad_disk hn]
      exact ((isCompact_closedBall _ _).image (pad n).continuous).isClosed
    obtain ⟨A,hA,e⟩ := ha.global_extension hc
    refine ⟨trim hm ∘ A ∘ pad n,(trim hm).contDiff.comp (hA.comp (pad n).contDiff),fun x => ?_⟩
    change trim hm (A (point x)) = _
    rw [e (point_mem hn x),h,trim_point]

def express (f : B n → B m) : V → V := extend point (point ∘ f) id

theorem express_apply (hn : n ≤ 10) (f : B n → B m) (x : B n) :
    express f (point x) = point (f x) := (point_inj hn).extend_apply _ _ _

theorem maps (hn : n ≤ 10) (hm : m ≤ 10) (h : ∀ x, a (point x) = point (f x)) :
    MapsTo a (disk n) (disk m) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (full hn).ge hx
  rw [h]
  exact point_mem hm _

theorem recover_map (hn : n ≤ 10) (hm : m ≤ 10) (h : MapsTo a (disk n) (disk m)) :
    ∃ f : B n → B m, ∀ x, a (point x) = point (f x) := by
  choose f hf using fun x => (full hm).ge (h (point_mem hn x))
  exact ⟨f,fun x => (hf x).symm⟩

theorem continuous_iff (hn : n ≤ 10) (hm : m ≤ 10)
    (h : ∀ x, a (point x) = point (f x)) :
    Continuous f ↔ ContinuousOn a (disk n) := by
  rw [← full hn,← image_univ,(point_embedding hn).isInducing.continuousOn_image_iff,
    continuousOn_univ,show a ∘ point = point ∘ f from funext h,
    ← (point_embedding hm).continuous_iff]

theorem left_iff (hn : n ≤ 10) (h : ∀ x, a (point x) = point (f x))
    (k : ∀ y, b (point y) = point (g y)) :
    LeftInverse g f ↔ LeftInvOn b a (disk n) := by
  constructor
  · intro l z hz
    obtain ⟨x,rfl⟩ := (full hn).ge hz
    rw [h,k,l x]
  · intro l x
    have eq := l (point_mem hn x)
    rw [h,k] at eq
    exact point_inj hn eq

end Brunnian.StandardDisk
