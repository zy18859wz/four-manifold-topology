module

public import Brunnian.Appendix.Meridians
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Product tubes and the compact exterior in arbitrary dimension

The given tube charts have the whole normal plane as domain. The
compact tubular neighborhoods are their restrictions to closed unit
disks. The extra radial room makes the two-sided collars explicit.
All topological statements apply before any smoothness hypothesis.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Appendix Manifold unitInterval
open scoped Manifold ContDiff

variable {n m : ℕ}

structure Tubes (L : Link n m) where
  map : Fin m → S n × ℂ → S (n+2)
  op : ∀ i, IsOpenEmbedding (map i)
  core : ∀ i u, map i (u,0) = L.param i u
  disjoint : Pairwise fun i j => Disjoint (range (map i)) (range (map j))

namespace Tubes
variable {L : Link n m} (T : Tubes L)

def Smooth : Prop :=
  ∀ i, IsSmoothEmbedding ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 (n+2)) ∞ (T.map i)

def solid (i : Fin m) : Set (S (n+2)) :=
  T.map i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)

def tube (i : Fin m) : Set (S (n+2)) :=
  T.map i '' (univ ×ˢ Metric.ball (0 : ℂ) 1)

def exterior : Set (S (n+2)) := (⋃ i, T.tube i)ᶜ
abbrev X := ↥T.exterior

theorem compact_solid (i : Fin m) : IsCompact (T.solid i) :=
  (isCompact_univ.prod (isCompact_closedBall (0:ℂ) 1)).image (T.op i).continuous

theorem open_tube (i : Fin m) : IsOpen (T.tube i) :=
  (T.op i).isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)

theorem closed : IsClosed T.exterior := (isOpen_iUnion T.open_tube).isClosed_compl

theorem compact : IsCompact T.exterior := T.closed.isCompact

instance : CompactSpace T.X := isCompact_iff_compactSpace.mp T.compact

variable {i j : Fin m} {p q : S n × ℂ}

theorem joint (h : T.map i p = T.map j q) : i = j ∧ p = q := by
  have e : i = j := by
    by_contra a
    exact disjoint_left.mp (T.disjoint a) ⟨p,h⟩ (mem_range_self q)
  subst j
  exact ⟨rfl,(T.op i).injective h⟩

theorem support (i : Fin m) (p : S n × ℂ) :
    T.map i p ∈ L.support ↔ p.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j,u,a⟩ := mem_iUnion.mp h
    rw [← T.core] at a
    exact congrArg Prod.snd (T.joint a.symm).2
  · rintro h
    exact mem_iUnion.mpr ⟨i,p.1,(T.core i _).symm.trans
      (congrArg (T.map i) (Prod.ext rfl h.symm))⟩

theorem in_solid (i : Fin m) (p : S n × ℂ) :
    T.map i p ∈ T.solid i ↔ ‖p.2‖ ≤ 1 := by
  rw [solid,(T.op i).injective.mem_set_image]
  simp

theorem in_tube (i : Fin m) (p : S n × ℂ) :
    T.map i p ∈ T.tube i ↔ ‖p.2‖ < 1 := by
  rw [tube,(T.op i).injective.mem_set_image]
  simp

theorem in_exterior (i : Fin m) (p : S n × ℂ) :
    T.map i p ∈ T.exterior ↔ 1 ≤ ‖p.2‖ := by
  constructor
  · intro h
    exact le_of_not_gt fun a => h (mem_iUnion.mpr ⟨i,(T.in_tube i p).mpr a⟩)
  · intro h u
    obtain ⟨j,q,hq,e⟩ := mem_iUnion.mp u
    obtain ⟨rfl,rfl⟩ := T.joint e
    exact h.not_gt ((T.in_tube j q).mp ⟨_,hq,rfl⟩)

theorem exterior_sub : T.exterior ⊆ L.supportᶜ := by
  intro y h k
  obtain ⟨i,u,rfl⟩ := mem_iUnion.mp k
  rw [← T.core,T.in_exterior] at h
  norm_num at h

def incl : C(T.X,L.Complement) := ContinuousMap.inclusion T.exterior_sub

@[simp] theorem incl_val (x : T.X) : (T.incl x).val = x.val := rfl

def face (i : Fin m) : C(S n × Circle,T.X) :=
  ⟨fun p => ⟨T.map i (p.1,p.2.val),
      (T.in_exterior i _).mpr (Circle.norm_coe p.2).ge⟩,
    ((T.op i).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩

@[simp] theorem face_val (i : Fin m) (p : S n × Circle) :
    (T.face i p).val = T.map i (p.1,p.2.val) := rfl

def radial (i : Fin m) (z : Circle) : C(S n × I,S (n+2)) :=
  ⟨fun p => T.map i (p.1,p.2.val • z.val),
    (T.op i).continuous.comp
      (continuous_fst.prodMk (continuous_snd.subtype_val.smul continuous_const))⟩

@[simp] theorem radial_zero (i : Fin m) (z : Circle) (u : S n) :
    T.radial i z (u,0) = L.param i u := by
  change T.map i (u,(0:ℝ) • z.val) = _
  rw [zero_smul,T.core]

@[simp] theorem radial_one (i : Fin m) (z : Circle) (u : S n) :
    T.radial i z (u,1) = (T.face i (u,z)).val := by
  change T.map i (u,(1:ℝ) • z.val) = _
  rw [one_smul]
  rfl

end Tubes
end Brunnian.AppendixTube
