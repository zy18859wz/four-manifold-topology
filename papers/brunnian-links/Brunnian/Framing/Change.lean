module

public import Brunnian.Framing.Twist
public import Brunnian.AppendixTube.Inverse

/-!
# Simultaneous coordinate changes on the tubes

A reframing preserves the normal radius, so the link and its compact
exterior remain the very same subsets of the ambient sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function Manifold Appendix AppendixTube Topology Filter
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m}

structure Frame (n : ℕ) where
  disk : (S n × ℂ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,ℂ),(𝓡 n).prod 𝓘(ℝ,ℂ)⟯ (S n × ℂ)
  boundary : C(S n × Circle,S n × Circle)
  core : ∀ u, disk (u,0) = (u,0)
  radius : ∀ p, ‖(disk p).2‖ = ‖p.2‖
  face : ∀ p, disk (p.1,p.2.val) = ((boundary p).1,((boundary p).2 : ℂ))

namespace Frame

def identity (n : ℕ) : Frame n where
  disk := Diffeomorph.refl _ _ _
  boundary := ContinuousMap.id _
  core _ := rfl
  radius _ := rfl
  face _ := rfl

def rotate (k : ℤ) : Frame 1 where
  disk := diskTwist k
  boundary := twist k
  core := spin_core k
  radius := spin_norm k
  face := diskTwist_on_face k

def reflect (n : ℕ) : Frame n where
  disk := (Diffeomorph.refl _ _ _).prodCongr Complex.conjCLE.toDiffeomorph
  boundary := ⟨fun p => (p.1,p.2⁻¹),continuous_fst.prodMk continuous_snd.inv⟩
  core _ := Prod.ext rfl (map_zero Complex.conjCLE)
  radius p := Complex.norm_conj p.2
  face p := Prod.ext rfl (Circle.coe_inv_eq_conj p.2).symm

def thenFrame (a b : Frame n) : Frame n where
  disk := a.disk.trans b.disk
  boundary := b.boundary.comp a.boundary
  core u := by change b.disk (a.disk (u,0)) = _; rw [a.core,b.core]
  radius p := (b.radius _).trans (a.radius p)
  face p := by
    change b.disk (a.disk (p.1,p.2.val)) = _
    rw [a.face]
    exact b.face (a.boundary p)

end Frame

def change (T : Tubes L) (a : Fin m → Frame n) : Tubes L where
  map i := T.map i ∘ (a i).disk
  op i := (T.op i).comp (a i).disk.toHomeomorph.isOpenEmbedding
  core i u := by rw [comp_apply,(a i).core,T.core]
  disjoint i j h := (T.disjoint h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

theorem same_tube (T : Tubes L) (a : Fin m → Frame n) (i : Fin m) :
    (change T a).tube i = T.tube i := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change T.map i ((a i).disk p) ∈ T.tube i
    rw [T.in_tube,(a i).radius]
    simpa using hp.2
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,rfl⟩ := (a i).disk.surjective p
    change (change T a).map i q ∈ _
    rw [Tubes.in_tube]
    have k : ‖((a i).disk q).2‖ < 1 := by simpa using hp.2
    rwa [(a i).radius] at k

theorem same_exterior (T : Tubes L) (a : Fin m → Frame n) :
    (change T a).exterior = T.exterior := by
  simp only [Tubes.exterior,same_tube]

theorem change_face (T : Tubes L) (a : Fin m → Frame n) (i : Fin m) :
    (change T a).incl.comp ((change T a).face i) =
      (T.incl.comp (T.face i)).comp (a i).boundary := by
  ext1 p
  apply Subtype.ext
  exact congrArg (T.map i) ((a i).face p)

/-- Smoothness of both chart directions only on their actual domains. -/
def ChartSmooth (T : Tubes L) : Prop :=
  ∀ i, ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 (n+2)) ∞ (T.map i) ∧
    ∀ p, ContMDiffAt (𝓡 (n+2)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (T.inverse i) (T.map i p)

theorem coordinates {T : Tubes L} (h : T.Smooth) : ChartSmooth T :=
  fun i => ⟨(h i).contMDiff,T.inverse_smooth h i⟩

theorem change_smooth {T : Tubes L} (h : ChartSmooth T) (a : Fin m → Frame n) :
    ChartSmooth (change T a) := by
  intro i
  refine ⟨(h i).1.comp (a i).disk.contMDiff,fun p => ?_⟩
  have hc := (a i).disk.symm.contMDiff.contMDiffAt.comp
    (T.map i ((a i).disk p)) ((h i).2 ((a i).disk p))
  apply hc.congr_of_eventuallyEq
  filter_upwards [T.inverse_right i ((a i).disk p)] with y hy
  change (change T a).inverse i y = (a i).disk.symm (T.inverse i y)
  have e : (change T a).map i ((a i).disk.symm (T.inverse i y)) = y := by
    change T.map i ((a i).disk ((a i).disk.symm _)) = y
    rw [Diffeomorph.apply_symm_apply,hy]
  exact (congrArg ((change T a).inverse i) e.symm).trans ((change T a).inverse_left i _)

end Brunnian.Framing
