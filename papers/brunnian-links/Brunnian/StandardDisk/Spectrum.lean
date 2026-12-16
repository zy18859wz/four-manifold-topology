module

public import Brunnian.StandardDisk.Peripheral

/-!
# The divisor formula in the Euclidean disk complement

All the groups are based at ordinary points of the indicated subspace.
The marking uses the actual inclusion of the exterior into the punctured
closed ball. The smooth atlas is inherited from Euclidean four-space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Classifying
open Appendix (E LocalGenerator)
open StandardSphere (pad)

variable {m : ℕ} {L : Link m} {D : LinkData (Fin m)} {N Z : Four}
    {a : V → V} {X : Set (E 4)} {p : Fin m → ℕ}

def includeMap {Y : Set (E 4)} (s : X ⊆ Y) : C(X,Y) :=
  ⟨Set.inclusion s,continuous_inclusion s⟩

structure SpectrumAt (L : Link m) (X : Set (E 4)) (p : Fin m → ℕ) : Prop where
  regular : Regular X
  subset : X ⊆ L.punctured
  tubes : ∃ u, Tubes L u
  at_point : ∀ x : X, let f := includeMap subset
    Bijective (FundamentalGroup.map f x) ∧
    (∃ b : FreeGroup (Fin m) ≃* FundamentalGroup X x, ∀ i,
      L.Meridian (f x) i (FundamentalGroup.map f x (b (FreeGroup.of i)))) ∧
    (∀ i y u (h : Tubes L u) (r : Radius) (z : B 2),
      L.Meridian (f x) i (FundamentalGroup.map f x y) ↔
        LocalGenerator (h.normalCircle i r z) (f x) (FundamentalGroup.map f x y)) ∧
    ∀ μ : Fin m → FundamentalGroup X x,
      (∀ i, L.Meridian (f x) i (FundamentalGroup.map f x (μ i))) →
      regular.atlas.cyclicSurgery x = divisorPairs (fun i => Group.Abelianization.of (μ i)) p

theorem image_divisors {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (v : Fin m → G) (p : Fin m → ℕ) :
    (fun z => (e '' z.1,z.2)) '' divisorPairs v p = divisorPairs (e ∘ v) p := by
  ext ⟨s,d⟩
  constructor
  · rintro ⟨⟨t,k⟩,⟨hk,i,rfl,hi⟩,eq⟩
    rw [← eq]
    exact ⟨hk,i,by simp [signedClass],hi⟩
  · rintro ⟨hd,i,rfl,hi⟩
    exact ⟨(signedClass (v i),d),⟨hd,i,rfl,hi⟩,by simp [signedClass]⟩

theorem spectrum_of_display (W : Whitney) (d : Relative.Display Z D p)
    (ha : IsDiff a (disk 4) Relative.plus)
    (e : Relative.displayed a L.coordinates = Relative.upper D)
    (t : ∃ u, Tubes L u)
    (hn : N.pts = Relative.plus \ ⋃ i, Relative.upper D i)
    (k : Emb N D.O) (hk : k.f = id) (bk : Bijective k.π)
    (sx : X ⊆ L.punctured) (hz : IsDiff a (pad 4 '' X) Z.pts) : SpectrumAt L X p := by
  have hb : IsDiff a (pad 4 '' L.punctured) N.pts := by
    rw [hn,← e]
    exact L.punctured_chart ha
  obtain ⟨j,b,hj,bj,_,me⟩ := d.marked
  have basis : MeridianBasis D.O D.u (b.trans (j.equiv bj)) := me
  have sub : MapsTo j.f Z.pts N.pts := by
    rw [hj,← hz.image]
    exact image_subset_iff.mpr (hb.maps.mono_left (image_mono sx))
  obtain ⟨s,hs,bs⟩ := j.factor_bijective bj k hk bk sub
  have si := hs.trans hj
  let r := Regular.of_chart hz
  let q := Regular.of_chart hb
  let P := r.model hz
  let Q := q.model hb
  let f := includeMap sx
  have trace (x : X) : s.f (P.point x) = Q.point (f x) := by rw [si]; rfl
  refine ⟨r,sx,t,fun x => ?_⟩
  obtain ⟨c,ec⟩ := P.based_induced Q f s.induced trace (P.basing x)
  let α : Z.π ≃* FundamentalGroup X x := P.basedLoops (P.basing x)
  let β : N.π ≃* FundamentalGroup L.punctured (f x) := Q.basedLoops c
  have eq (y : Z.π) : β (s.π y) = FundamentalGroup.map f x (α y) := ec y
  have test (i : Fin m) (y : Z.π) :
      (Meridian D.O (D.u i) (j.π y) ↔ L.Meridian (f x) i (FundamentalGroup.map f x (α y))) ∧
      ∀ u (h : Tubes L u) (r : Radius) (z : B 2),
        L.Meridian (f x) i (FundamentalGroup.map f x (α y)) ↔
          LocalGenerator (h.normalCircle i r z) (f x) (FundamentalGroup.map f x (α y)) := by
    rw [← eq]
    exact peripheral_iff ha e t hn q hb k hk bk s si j hj basis c i y
  refine ⟨?_,⟨b.trans α,fun i => (test i _).1.mp (me i)⟩,?_,?_⟩
  · apply (Bijective.of_comp_iff (FundamentalGroup.map f x) α.bijective).mp
    rw [← (show β ∘ s.π = FundamentalGroup.map f x ∘ α from funext eq)]
    exact β.bijective.comp bs
  · intro i y
    obtain ⟨w,rfl⟩ := α.surjective y
    exact (test i w).2
  · intro μ hμ
    let γ : Fin m → Z.π := α.symm ∘ μ
    have lift (i) : α (γ i) = μ i := α.apply_symm_apply _
    have hγ (i) : Meridian D.O (D.u i) (j.π (γ i)) := by
      apply (test i (γ i)).1.mpr
      rw [lift]
      exact hμ i
    have h : cyclicSurgery P.body = divisorPairs (fun i => Group.Abelianization.of (γ i)) p :=
      d.formula j hj bj γ hγ
    rw [P.cyclic_eq W x,h]
    refine (image_divisors (P.abIso x) (fun i => Group.Abelianization.of (γ i)) p).trans ?_
    apply congrArg (fun v => divisorPairs v p)
    funext i
    exact (P.abIso_of (P.basing x) (γ i)).trans (congrArg _ (lift i))

end Brunnian.StandardDisk
