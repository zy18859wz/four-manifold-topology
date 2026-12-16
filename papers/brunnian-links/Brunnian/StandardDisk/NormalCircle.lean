module

public import Brunnian.StandardDisk.Tubes
public import Brunnian.StandardDisk.Complement
public import Brunnian.Relative.MeridianFibers
public import Brunnian.Euclidean.Generators

/-!
# Ordinary normal circles in a disk tube

The circle is in the first Euclidean coordinate plane. The point of
the core disk may lie on its boundary. All positive normal radii up
to the full tube radius are allowed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open Appendix (E S LocalGenerator)
open StandardSphere (pad pad_embedding pad_disk)
open scoped ContDiff Manifold

variable {m : ℕ} {L : Link m} {u : Fin m → E 4 → E 4} {a : V → V}

/-- Complement in the closed ball, retaining the punctured ambient boundary. -/
def Link.punctured (L : Link m) : Set (E 4) :=
  closed 4 \ Subtype.val '' L.support

theorem Link.domain_subset (L : Link m) : (L.domain : Set (E 4)) ⊆ L.punctured :=
  sdiff_subset_sdiff_left Metric.ball_subset_closedBall

theorem Link.punctured_image (L : Link m) :
    pad 4 '' L.punctured = Brunnian.disk 4 \ ⋃ i, L.coordinates i := by
  rw [punctured,image_sdiff (pad_embedding (by decide : 4 ≤ 10)).injective,
    pad_disk (by decide : 4 ≤ 10),L.coordinates_support,← image_comp]
  rfl

theorem Link.punctured_chart (L : Link m) (ha : IsDiff a (Brunnian.disk 4) Relative.plus) :
    IsDiff a (pad 4 '' L.punctured)
      (Relative.plus \ ⋃ i, Relative.displayed a L.coordinates i) := by
  rw [L.punctured_image]
  exact ha.sdiff (iUnion_subset L.coordinates_subset) image_iUnion

abbrev Radius := Ioc (0 : ℝ) 1

/-- A normal circle in the literal unit product. -/
def normalPoint (r : Radius) (z : B 2) (x : S 1) : E 4 :=
  !₂[r.val * x.val 0,r.val * x.val 1,z.val 0,z.val 1]

theorem pad_normalPoint (r : Radius) (z : B 2) (x : S 1) :
    pad 4 (normalPoint r z x) =
      Packing.pair 2 (r.val • StandardSphere.point x) (point z) := by
  funext i
  fin_cases i <;> rfl

theorem normalPoint_mem (r : Radius) (z : B 2) (x : S 1) :
    normalPoint r z x ∈ Product.box \ Product.core := by
  let h := (pad_embedding (by decide : 4 ≤ 10)).injective
  apply h.mem_set_image.mp
  rw [image_sdiff h,Product.box_image,Product.core_image,pad_normalPoint]
  exact (Relative.NormalFiber.section_emb r.property.1 r.property.2
    (point_mem (by decide) z)).maps (StandardSphere.point_mem (by decide) x)

theorem normalPoint_continuous (r : Radius) (z : B 2) : Continuous (normalPoint r z) := by
  apply (pad_embedding (by decide : 4 ≤ 10)).continuous_iff.mpr
  have e : pad 4 ∘ normalPoint r z =
      fun x => Packing.pair 2 (r.val • StandardSphere.point x) (point z) :=
    funext (pad_normalPoint r z)
  rw [e]
  exact (Packing.pair_smooth 2).continuous.comp
    (((StandardSphere.point_embedding (by decide : 1 < 10)).continuous.const_smul r.val).prodMk
      continuous_const)

theorem Tubes.puncture (h : Tubes L u) (i : Fin m) :
    MapsTo (u i) (Product.box \ Product.core) L.punctured := by
  intro x hx
  refine ⟨(h.emb i).maps hx.1,?_⟩
  rintro ⟨y,hy,ey⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain ⟨w,hw,ew⟩ := (h.center j).ge ⟨y,hj,ey⟩
  by_cases e : j = i
  · subst j
    exact hx.2 ((h.emb i).inj hw.1 hx.1 ew ▸ hw)
  exact disjoint_left.mp (h.disjoint e) ⟨_,hw.1,ew⟩ ⟨_,hx.1,rfl⟩

def Tubes.normalCircle (h : Tubes L u) (i : Fin m) (r : Radius) (z : B 2) :
    C(S 1,L.punctured) where
  toFun x := ⟨u i (normalPoint r z x),h.puncture i (normalPoint_mem r z x)⟩
  continuous_toFun := ((h.emb i).smooth.continuousOn.comp_continuous
    (normalPoint_continuous r z) (fun x => (normalPoint_mem r z x).1)).subtype_mk _

/-- A generator of any geometric normal circle, transported along
any path to the chosen basepoint. Both signs are included. -/
def Link.Meridian (L : Link m) (x : L.punctured) (i : Fin m)
    (μ : FundamentalGroup L.punctured x) : Prop :=
  ∃ (u : Fin m → E 4 → E 4) (h : Tubes L u) (r : Radius) (z : B 2),
    LocalGenerator (h.normalCircle i r z) x μ

end Brunnian.StandardDisk
