module

public import Brunnian.Appendix.PairChart
public import Brunnian.Appendix.Clamp

/-!
# Local generator independence in charts of a pair

No differential structure, choice of normal orientation or global
trivialization of the normal bundle is needed. The method works even if
the local group does not inject into the global group.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.PairChart
open Set Function Metric Topology ContinuousMap Hollow

variable {n m : ℕ} {L : Link n m} (A B : PairChart L)

theorem inner {U : Set (S (n+2))} (ho : IsOpen U) (h : A.a 0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall (0 : Model n) r, A.a x ∈ U := by
  obtain ⟨r,hr,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.preimage A.op.continuous).mem_nhds (show (0 : Model n) ∈ A.a ⁻¹' U from h))
  exact ⟨r,hr,fun _ hx => q hx⟩

theorem restrict {r : ℝ} (hr : 0 < r)
    (sub : ∀ x ∈ closedBall (0 : Model n) r, A.a x ∈ range B.a) :
    ∃ j : C(Hollow n,Hollow n), B.incl.comp j = A.incl.comp (clamp hr) := by
  have hit (x : Hollow n) : ∃ y : Hollow n, B.incl y = A.incl (clamp hr x) := by
    obtain ⟨y,hy⟩ := sub _ (clamp_mem hr x)
    have h : y.2 ≠ 0 := by
      intro h
      have q : B.a y ∈ L.support := (B.pair _ _).mpr h
      rw [hy] at q
      exact (clamp hr x).property ((A.pair _ _).mp q)
    exact ⟨⟨y,h⟩,Subtype.ext hy⟩
  choose j hj using hit
  have e : B.incl ∘ j = A.incl.comp (clamp hr) := funext hj
  have c : Continuous j := B.open_incl.isEmbedding.continuous_iff.mpr
    (e.symm ▸ (A.incl.comp (clamp hr)).continuous)
  exact ⟨⟨j,c⟩,ContinuousMap.ext hj⟩

theorem compare (h : A.a 0 = B.a 0) :
    ∃ j k : C(Hollow n,Hollow n), A.incl.Homotopic (B.incl.comp j) ∧
      (j.comp k).Homotopic (ContinuousMap.id _) := by
  obtain ⟨r,hr,sub⟩ := A.inner B.op.isOpen_range ⟨0,h.symm⟩
  obtain ⟨j,hj⟩ := A.restrict B hr sub
  obtain ⟨d,hd,small⟩ := B.inner (A.op.isOpenMap _ (isOpen_ball (x := 0) (ε := r)))
    ⟨0,mem_ball_self hr,h⟩
  obtain ⟨k,hk⟩ := B.restrict A hd (fun x hx => by
    obtain ⟨y,_,hy⟩ := small x hx
    exact ⟨y,hy⟩)
  have id : j.comp k = clamp hd := by
    ext1 x
    apply B.open_incl.injective
    have hq : A.incl (k x) = B.incl (clamp hd x) := DFunLike.congr_fun hk x
    obtain ⟨y,hy,ey⟩ := small _ (clamp_mem hd x)
    have e : (k x).val = y := A.op.injective
      ((congrArg Subtype.val hq).trans ey.symm)
    have hy' := clamp_fixed hr (k x) (e.symm ▸ ball_subset_closedBall hy)
    exact (DFunLike.congr_fun hj (k x)).trans ((congrArg A.incl hy').trans hq)
  refine ⟨j,k,?_,id.symm ▸ clamp_homotopic hd⟩
  rw [hj]
  exact Homotopic.comp (Homotopic.refl A.incl) (clamp_homotopic hr).symm

theorem changeChart (h : A.a 0 = B.a 0) {b : L.Complement}
    {μ : FundamentalGroup L.Complement b} (u : LocalGenerator A.incl b μ) :
    LocalGenerator B.incl b μ := by
  obtain ⟨j,k,q,w⟩ := A.compare B h
  exact (u.homotopic q).along w (core n CircleMap.start) (joined _) (cyclic _)

end Brunnian.Appendix.PairChart
